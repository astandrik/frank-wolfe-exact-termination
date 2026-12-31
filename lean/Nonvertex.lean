import Analysis
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.KreinMilman

/-!
# A uniform horizon for finite hits away from the vertices

For the squared norm objective and a fixed finite set of atoms, every successful run has a
uniformly bounded first hitting time when the minimizer is not an atom. The horizon is
independent of the starting point and of all choices at ties. Infinite runs are allowed.

* `FW.Quadratic.bound_of_gap` proves the explicit bound for a positive candidate gap.
* `FW.Quadratic.finite_horizon` and `FW.Quadratic.uniform_test` obtain a uniform cutoff.
* `FW.Quadratic.polytope_dichotomy` combines both cases for the true vertices and derivative.
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace FW

/-- A linear comparison on the generating atoms extends to their convex hull.
The same selected atoms and line searches therefore define a run on the hull. -/
lemma Run.on_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {f : E → ℝ} {g : E → E →ₗ[ℝ] ℝ} {x v : ℕ → E} {t : ℕ → ℝ}
    (R : Run A f g x v t) : Run (convexHull ℝ A) f g x v t := by
  refine ⟨subset_convexHull ℝ _ R.start, R.atom_mem, ?_, R.fraction, R.step, R.search⟩
  intro i w hw
  let ℓ := g (x i)
  suffices convexHull ℝ A ⊆ {z | ℓ (v i) ≤ ℓ z} from this hw
  apply convexHull_min (fun z hz ↦ R.oracle i z hz)
  intro p hp q hq a b ha hb hab
  change ℓ (v i) ≤ ℓ p at hp
  change ℓ (v i) ≤ ℓ q at hq
  change ℓ (v i) ≤ ℓ (a • p + b • q)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
    congrArg (fun s ↦ s * ℓ (v i)) hab]

namespace Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Set E} {c : E} {D : ℝ} {x v : ℕ → E} {t : ℕ → ℝ}

def objective (z : E) : ℝ := ‖z‖ ^ 2

def derivative (z : E) : E →ₗ[ℝ] ℝ := (2 : ℝ) • innerₗ E z

lemma derivative_apply (z w : E) : derivative z w = 2 * ⟪z, w⟫ := rfl

lemma expansion (z w : E) :
    objective z + derivative z (w - z) + 2 / 2 * ‖w - z‖ ^ 2 = objective w := by
  rw [objective, objective, derivative_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm z w]
  ring

/-- The exact norm expansion gives both curvature bounds on any convex feasible set. -/
lemma problem (hA : Convex ℝ A) (hc : c ∈ A) (opt : IsMinOn objective A c)
    (hD : 0 < D) (diam : ∀ p ∈ A, ∀ q ∈ A, ‖q - p‖ ≤ D) :
    Problem A objective derivative c 2 2 D where
  atom := hc
  mu_nonneg := by norm_num
  mu_le := le_rfl
  smooth_pos := by norm_num
  diam_pos := hD
  diam := by rw [hA.convexHull_eq]; exact diam
  optimal := by rw [hA.convexHull_eq]; exact fun _ hz ↦ opt hz
  lower z _ w _ := (expansion z w).le
  upper z _ w _ := (expansion z w).ge

lemma run_exists (fin : A.Finite) {z : E} (hz : z ∈ convexHull ℝ A) :
    ∃ x v t, Run A objective derivative x v t ∧ x 0 = z :=
  FW.exists_run fin (continuous_norm.pow 2).continuousOn hz

private lemma line_problem (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (i : ℕ) :
    Problem (segment ℝ (x i) (v i)) objective derivative (x (i + 1)) 2 2 D := by
  have sub := (convex_convexHull ℝ (convexHull ℝ A)).segment_subset
    (R.on_hull.feasible i) (R.on_hull.atom_mem i)
  apply problem (convex_segment _ _) _ _ P.diam_pos
    (fun _ hp _ hq ↦ P.diam _ (sub hp) _ (sub hq))
  · rw [segment_eq_image]
    exact ⟨t i, R.fraction i, (R.step i).symm⟩
  · intro p hp
    rw [segment_eq_image] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact R.search i s hs

/-- The output of every step taken away from the optimum is orthogonal to the
remaining direction towards the selected atom, including at a full step. -/
lemma output_orthogonal (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {i : ℕ} (hi : x i ≠ c) :
    0 < t i ∧ ⟪x (i + 1), x (i + 1) - v i⟫ = 0 := by
  let ℓ := derivative (x (i + 1))
  have S := line_problem P R i
  have hv : 0 ≤ ℓ (v i - x (i + 1)) :=
    S.stationary (subset_convexHull ℝ _ (right_mem_segment ℝ (x i) (v i)))
  have hx : 0 ≤ ℓ (x i - x (i + 1)) :=
    S.stationary (subset_convexHull ℝ _ (left_mem_segment ℝ (x i) (v i)))
  rw [map_sub] at hv hx
  have ht : 0 < t i := by
    refine (R.fraction i).1.lt_of_ne ?_
    intro he
    have hstep : x (i + 1) = x i := by simpa [← he] using R.step i
    have hgap := P.gap_growth R.on_hull i
    rw [gap, map_sub] at hgap
    unfold ℓ at hv
    rw [hstep] at hv
    linarith only [hgap, hv, pow_pos (norm_sub_pos_iff.mpr hi) 2]
  have heq := congrArg ℓ (R.step i)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
  have hle : ℓ (v i) ≤ ℓ (x (i + 1)) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [heq, mul_nonneg (sub_nonneg.mpr (R.fraction i).2) hx]
  have hz : ℓ (x (i + 1) - v i) = 0 := by rw [map_sub]; linarith
  change derivative _ _ = 0 at hz
  rw [derivative_apply] at hz
  exact ⟨ht, by linarith only [hz]⟩

/-- The possible predecessor states when the last selected atom is `w`. -/
def ray (c w : E) (s : ℝ) : E := c + s • (c - w)

lemma last_ray (R : Run A objective derivative x v t) (hout : c ∉ A)
    {j : ℕ} (hne : x j ≠ c) (hhit : x (j + 1) = c) :
    ∃ s : ℝ, 0 < s ∧ x j = ray c (v j) s := by
  have heq := (R.step j).symm.trans hhit
  have ht : 0 < t j := by
    refine (R.fraction j).1.lt_of_ne ?_
    intro he
    exact hne (by simpa [← he] using heq)
  have ht' : t j < 1 := by
    refine (R.fraction j).2.lt_of_ne ?_
    intro he
    have hvc : v j = c := by simpa [he] using heq
    exact hout (hvc ▸ R.atom j)
  have hd := sub_pos.mpr ht'
  refine ⟨t j / (1 - t j), div_pos ht hd, ?_⟩
  apply smul_right_injective E hd.ne'
  change (1 - t j) • x j = (1 - t j) • (c + (t j / (1 - t j)) • (c - v j))
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hd.ne', smul_sub, sub_smul, one_smul]
  rw [sub_smul, one_smul] at heq
  rw [← heq]
  module

private lemma quadratic_finite {a b d : ℝ} (ha : a ≠ 0) :
    {s : ℝ | a * s ^ 2 + b * s + d = 0}.Finite := by
  by_cases h : ∃ r : ℝ, a * r ^ 2 + b * r + d = 0
  · obtain ⟨r, hr⟩ := h
    apply ((Set.finite_singleton (-b / a - r)).insert r).subset
    intro s hs
    change a * s ^ 2 + b * s + d = 0 at hs
    have heq : (s - r) * (a * (s + r) + b) = 0 := by linarith only [hs, hr]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases mul_eq_zero.mp heq with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · right
      rw [eq_sub_iff_add_eq, eq_div_iff ha]
      linarith only [h₂]
  · exact Set.finite_empty.subset fun s hs ↦ (h ⟨s, hs⟩).elim

/-- Parameters compatible with the last atom `w` and preceding atom `u`. -/
def parameters (c u w : E) : Set ℝ :=
  {s | 0 < s ∧ ⟪ray c w s, ray c w s - u⟫ = 0}

lemma ray_quadratic (c u w : E) (s : ℝ) :
    ⟪ray c w s, ray c w s - u⟫ =
      ‖c - w‖ ^ 2 * s ^ 2 + (⟪c - w, c - u⟫ + ⟪c, c - w⟫) * s + ⟪c, c - u⟫ := by
  unfold ray
  rw [show c + s • (c - w) - u = c - u + s • (c - w) by abel]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma finite_parameters {u w : E} (hw : c ≠ w) : (parameters c u w).Finite := by
  have hlead := (pow_pos (norm_sub_pos_iff.mpr hw) 2).ne'
  refine (quadratic_finite (b := ⟪c - w, c - u⟫ + ⟪c, c - w⟫) (d := ⟪c, c - u⟫)
    hlead).subset ?_
  intro s hs
  exact (ray_quadratic c u w s).symm.trans hs.2

/-- A finite superset of all penultimate states of successful runs of length at least two.
A candidate need not be reachable by a run. -/
def candidates (A : Set E) (c : E) : Set E :=
  ⋃ u ∈ A, ⋃ w ∈ A, ray c w '' parameters c u w

lemma finite_candidates (fin : A.Finite) (hout : c ∉ A) : (candidates A c).Finite :=
  fin.biUnion fun _ _ ↦ fin.biUnion fun w hw ↦
    (finite_parameters (c := c) (w := w) (fun he ↦ hout (he.symm ▸ hw))).image (ray c w)

/-- Positive objective gaps from the candidate set, ignoring all other roots. -/
def gaps (A : Set E) (c : E) : Set ℝ :=
  ((fun z ↦ objective z - objective c) '' candidates A c) ∩ Ioi 0

lemma finite_gaps (fin : A.Finite) (hout : c ∉ A) : (gaps A c).Finite :=
  ((finite_candidates fin hout).image _).inter_of_left _

lemma penultimate_mem (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A) {i : ℕ}
    (hT : FirstHit x c (i + 2)) : x (i + 1) ∈ candidates A c := by
  obtain ⟨s, hs, hy⟩ := last_ray R hout (hT.2 (i + 1) (by omega)) hT.1
  have horth := (output_orthogonal P R (hT.2 i (by omega))).2
  rw [hy] at horth
  exact Set.mem_iUnion₂.mpr ⟨v i, R.atom i, Set.mem_iUnion₂.mpr
    ⟨v (i + 1), R.atom (i + 1), s, ⟨hs, horth⟩, hy.symm⟩⟩

lemma penultimate_gap (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A) {i : ℕ}
    (hT : FirstHit x c (i + 2)) : objective (x (i + 1)) - objective c ∈ gaps A c := by
  refine ⟨⟨x (i + 1), penultimate_mem P R hout hT, rfl⟩, ?_⟩
  have hpos := norm_sub_pos_iff.mpr (hT.2 (i + 1) (by omega))
  exact lt_of_lt_of_le (by positivity) (P.growth (R.on_hull.feasible (i + 1)))

private lemma rate_step {B a b n : ℝ} (hB : 0 < B) (hn : 0 ≤ n)
    (ha : a ≤ 4 * B / (n + 3))
    (hb : b ≤ (1 - 2 / (n + 3)) * a + B * (2 / (n + 3)) ^ 2) :
    b ≤ 4 * B / (n + 1 + 3) := by
  have hfac : 0 ≤ 1 - 2 / (n + 3) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  calc
    b ≤ (1 - 2 / (n + 3)) * (4 * B / (n + 3)) + B * (2 / (n + 3)) ^ 2 := by
      linarith only [hb, mul_le_mul_of_nonneg_left ha hfac]
    _ ≤ 4 * B / (n + 1 + 3) := by
      field_simp
      nlinarith

/-- A unit trial at the first step and fractions `2/(j+3)` thereafter give the
sharper shift in the quadratic error bound. -/
lemma energy_le (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {j : ℕ} (hj : 1 ≤ j) :
    objective (x j) - objective c ≤ 4 * D ^ 2 / ((j : ℝ) + 3) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.cast_one]
    linarith only [P.energy_half R.on_hull (le_refl 1)]
  | succ j hj ih =>
    have hs : 2 / ((j : ℝ) + 3) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    rw [Nat.cast_succ]
    apply rate_step (pow_pos P.diam_pos 2) (Nat.cast_nonneg j) ih
    linarith only [P.recurrence R.on_hull j hs]

/-- If no positive candidate exists, every finite first hit takes at most one step. -/
theorem short_of_empty (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A) (hempty : gaps A c = ∅)
    {T : ℕ} (hT : FirstHit x c T) : T ≤ 1 := by
  by_contra! h
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ T from h)
  rw [hi, Nat.add_comm] at hT
  have hgap := penultimate_gap P R hout hT
  rw [hempty] at hgap
  exact hgap

/-- The explicit horizon follows from any positive lower bound on the candidate gaps. -/
theorem bound_of_gap (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A)
    {η : ℝ} (hη : 0 < η) (hmin : ∀ r ∈ gaps A c, η ≤ r)
    {T : ℕ} (hT : FirstHit x c T) (ht : 2 ≤ T) :
    (T : ℝ) + 2 ≤ 4 * D ^ 2 / η := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ht
  rw [hi, Nat.add_comm] at hT ⊢
  have hlow := hmin _ (penultimate_gap P R hout hT)
  have hhigh := energy_le P R (Nat.succ_pos i)
  have hmain := (le_div_iff₀ (by positivity)).mp (hlow.trans hhigh)
  rw [le_div_iff₀ hη, Nat.cast_add, Nat.cast_ofNat]
  rw [Nat.cast_succ] at hmain
  linarith only [hmain]

/-- A concrete cutoff when `η` is a lower bound for the positive candidate gaps. -/
def cutoff (D η : ℝ) : ℕ := max 1 (⌊4 * D ^ 2 / η⌋₊ - 2)

lemma first_le_cutoff (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A)
    {η : ℝ} (hη : 0 < η) (hmin : ∀ r ∈ gaps A c, η ≤ r)
    {T : ℕ} (hT : FirstHit x c T) : T ≤ cutoff D η := by
  unfold cutoff
  by_cases ht : 2 ≤ T
  · have hbound := bound_of_gap P R hout hη hmin hT ht
    have hfloor : T + 2 ≤ ⌊4 * D ^ 2 / η⌋₊ :=
      Nat.le_floor (by simpa using hbound)
    omega
  · omega

lemma least_gap (fin : A.Finite) (hout : c ∉ A) (hne : (gaps A c).Nonempty) :
    ∃ η ∈ gaps A c, 0 < η ∧ ∀ r ∈ gaps A c, η ≤ r := by
  obtain ⟨η, hη, hmin⟩ := (finite_gaps fin hout).isCompact.exists_isMinOn hne
    continuous_id.continuousOn
  exact ⟨η, hη, hη.2, fun _ hr ↦ hmin hr⟩

/-- A uniform upper bound for every finite first hit, without an equal-norm hypothesis.
The selected atoms themselves are from the original finite set. -/
theorem finite_horizon (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (hout : c ∉ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
      ∀ T, FirstHit x c T → T ≤ N := by
  obtain ⟨D, hD, hd⟩ := finite_diameter fin
  have P := problem (convex_convexHull ℝ A) hc opt hD hd
  by_cases hne : (gaps A c).Nonempty
  · obtain ⟨η, _, hη, hmin⟩ := least_gap fin hout hne
    exact ⟨cutoff D η, fun _ _ _ R _ hT ↦ first_le_cutoff P R hout hη hmin hT⟩
  · exact ⟨1, fun _ _ _ R _ hT ↦ short_of_empty P R hout
      (Set.not_nonempty_iff_eq_empty.mp hne) hT⟩

/-- One test at a fixed index decides whether a run will ever hit the minimizer.
The quantifiers allow a different start and different tie resolutions for every run. -/
theorem uniform_test (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (hout : c ∉ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
      ((∃ i, x i = c) ↔ x N = c) := by
  classical
  obtain ⟨N, hN⟩ := finite_horizon fin hc hout opt
  obtain ⟨D, hD, hd⟩ := finite_diameter fin
  have P := problem (convex_convexHull ℝ A) hc opt hD hd
  refine ⟨N, fun x v t R ↦ ⟨?_, fun h ↦ ⟨N, h⟩⟩⟩
  intro h
  have hT : FirstHit x c (Nat.find h) := ⟨Nat.find_spec h, fun _ ↦ Nat.find_min h⟩
  exact P.stays R.on_hull (P.unique (by norm_num)) (hN x v t R _ hT) hT.1

/-- The derivative supplied to the oracle agrees with the Fréchet derivative. -/
theorem fderiv_objective (z : E) :
    (fderiv ℝ objective z).toLinearMap = derivative z := by
  let L := (derivative z).mkContinuous (2 * ‖z‖) (by
    intro h
    rw [derivative_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_real_inner_le_norm z h])
  have hd : HasFDerivAt objective L z := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨ε, hε, ?_⟩
    intro y hy
    rw [dist_eq_norm] at hy
    change ‖objective y - objective z - derivative z (y - z)‖ ≤ ε * ‖y - z‖
    have heq : objective y - objective z - derivative z (y - z) = ‖y - z‖ ^ 2 := by
      linarith only [expansion z y]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  rw [hd.fderiv]
  rfl

/-- Optimality forces the constant term in the ray equation to be nonpositive. -/
lemma supporting (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    {u : E} (hu : u ∈ A) : ⟪c, c - u⟫ ≤ 0 := by
  have h := P.stationary (subset_convexHull ℝ _ (subset_convexHull ℝ A hu))
  rw [derivative_apply, ← neg_sub c u, inner_neg_right] at h
  linarith

private lemma positive_root_unique {a b d r s : ℝ} (ha : 0 < a) (hd : d ≤ 0)
    (hr : 0 < r) (hs : 0 < s) (h₁ : a * r ^ 2 + b * r + d = 0)
    (h₂ : a * s ^ 2 + b * s + d = 0) : r = s := by
  have heq : (r - s) * (a * r * s - d) = 0 := by
    linear_combination s * h₁ - r * h₂
  have hpos : 0 < a * r * s - d := sub_pos.mpr (hd.trans_lt (by positivity))
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos.ne')

/-- In the optimization setting each ordered pair has at most one positive parameter. -/
lemma parameter_unique (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (hout : c ∉ A) {u w : E} (hu : u ∈ A) (hw : w ∈ A) :
    (parameters c u w).Subsingleton := by
  intro r hr s hs
  have hne : c ≠ w := fun h ↦ hout (h.symm ▸ hw)
  exact positive_root_unique (pow_pos (norm_sub_pos_iff.mpr hne) 2) (supporting P hu)
    hr.1 hs.1 ((ray_quadratic c u w r).symm.trans hr.2)
    ((ray_quadratic c u w s).symm.trans hs.2)

/-- At most one candidate state per ordered pair of atoms. -/
theorem candidate_count (fin : A.Finite) (hout : c ∉ A)
    (P : Problem (convexHull ℝ A) objective derivative c 2 2 D) :
    (candidates A c).ncard ≤ A.ncard ^ 2 := by
  classical
  let F (p : E × E) := if h : (parameters c p.1 p.2).Nonempty then
      ray c p.2 (Classical.choose h) else c
  have hsub : candidates A c ⊆ F '' (A ×ˢ A) := by
    intro y hy
    simp only [candidates, Set.mem_iUnion, Set.mem_image] at hy
    obtain ⟨u, hu, w, hw, s, hs, rfl⟩ := hy
    refine ⟨(u, w), ⟨hu, hw⟩, ?_⟩
    have hne : (parameters c u w).Nonempty := ⟨s, hs⟩
    simp only [F, dif_pos hne]
    exact congrArg (ray c w) (parameter_unique P hout hu hw (Classical.choose_spec hne) hs)
  calc
    _ ≤ (F '' (A ×ˢ A)).ncard := Set.ncard_le_ncard hsub ((fin.prod fin).image F)
    _ ≤ (A ×ˢ A).ncard := Set.ncard_image_le (fin.prod fin)
    _ = _ := by rw [Set.ncard_prod, pow_two]

/-- The last selected atom has equality in the supporting inequality at the optimum. -/
lemma last_face (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {j : ℕ}
    (hT : FirstHit x c (j + 1)) : ⟪c, c - v j⟫ = 0 := by
  have h := (output_orthogonal P R (hT.2 j (Nat.lt_succ_self j))).2
  rwa [hT.1] at h

/-- On the actual final ray the excess is a pure square, even for `c ≠ 0`. -/
theorem last_gap_exact (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A) {j : ℕ}
    (hT : FirstHit x c (j + 1)) :
    ∃ s : ℝ, 0 < s ∧ x j = ray c (v j) s ∧
      objective (x j) - objective c = s ^ 2 * ‖c - v j‖ ^ 2 := by
  obtain ⟨s, hs, hy⟩ := last_ray R hout (hT.2 j (Nat.lt_succ_self j)) hT.1
  refine ⟨s, hs, hy, ?_⟩
  rw [hy, objective, objective, ray, norm_add_sq_real, real_inner_smul_right,
    last_face P R hT, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  ring

/-- A finite convex hull is generated by its extreme points, even when the supplied
generating set contains redundant points. -/
lemma vertex_hull (fin : A.Finite) :
    convexHull ℝ ((convexHull ℝ A).extremePoints ℝ) = convexHull ℝ A := by
  have hfin := fin.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have h := closure_convexHull_extremePoints (fin.isCompact_convexHull ℝ)
    (convex_convexHull ℝ A)
  rwa [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at h

/-- Every nonempty finite hull has a unique norm minimizer. -/
theorem exists_unique_minimum (fin : A.Finite) (hne : A.Nonempty) :
    ∃! z : E, z ∈ convexHull ℝ A ∧ IsMinOn objective (convexHull ℝ A) z := by
  obtain ⟨D, hD, hd⟩ := finite_diameter fin
  obtain ⟨z, hz, hopt⟩ := (fin.isCompact_convexHull ℝ).exists_isMinOn
    (hne.mono (subset_convexHull ℝ A)) (show ContinuousOn objective (convexHull ℝ A) from
      (continuous_norm.pow 2).continuousOn)
  have P := problem (convex_convexHull ℝ A) hz hopt hD hd
  refine ⟨z, ⟨hz, hopt⟩, ?_⟩
  rintro y ⟨hy, hyopt⟩
  exact P.unique (by norm_num) _ (subset_convexHull ℝ _ hy) (le_antisymm (hyopt hz) (hopt hy))

private lemma vertex_case (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    ∃ D H C q : ℝ, 0 < D ∧ 0 < H ∧ 1 ≤ D * H ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
      (∃ T, FirstHit x c T ∧ (x 0 ≠ c → (T : ℝ) ≤ timeBound 2 2 D H ‖x 0 - c‖)) ∧
      ∀ i, objective (x i) - objective c ≤ C * q ^ i := by
  obtain ⟨D, hD, hd⟩ := finite_diameter fin
  obtain ⟨ℓ, H, S⟩ := exposes_of_extreme fin hc hD
  have P : Problem A objective derivative c 2 2 D :=
    ⟨extremePoints_convexHull_subset hc, by norm_num, le_rfl, by norm_num, hD, hd,
      fun _ hz ↦ opt hz, fun p _ r _ ↦ (expansion p r).le, fun p _ r _ ↦ (expansion p r).ge⟩
  have hg (z : E) : |derivative c z| ≤ 2 * ‖c‖ * ‖z‖ := by
    rw [derivative_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_real_inner_le_norm c z]
  obtain ⟨C, q, hC, hq, hql, hgeo⟩ := absolute_geometric P S (by norm_num) (by positivity) hg
  refine ⟨D, H, C, q, hD, S.pos, S.scale, hC, hq, hql, ?_⟩
  intro x v t R
  obtain ⟨T, hT⟩ := strong_finite_hit P S R (by norm_num)
  exact ⟨⟨T, hT, fun h ↦ logarithmic_bound P S R (by norm_num) h hT⟩, hgeo x v t R⟩

/-- The quadratic dichotomy for the true vertices of a polytope.

Every vertex optimum is reached, with the logarithmic bound and a uniform geometric
absolute error estimate. At a nonvertex optimum all *finite* hitting times satisfy a
single uniform bound. No condition on ties or equality of the vertex norms is imposed. -/
theorem polytope_dichotomy (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    let V := (convexHull ℝ A).extremePoints ℝ
    let g := fun p : E ↦ (fderiv ℝ objective p).toLinearMap
    (∀ z ∈ convexHull ℝ A, ∃ x v t, Run V objective g x v t ∧ x 0 = z) ∧
    ((c ∈ V ∧ ∃ D H C q : ℝ,
      0 < D ∧ 0 < H ∧ 1 ≤ D * H ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run V objective g x v t →
        (∃ T, FirstHit x c T ∧
          (x 0 ≠ c → (T : ℝ) ≤ timeBound 2 2 D H ‖x 0 - c‖)) ∧
        ∀ i, objective (x i) - objective c ≤ C * q ^ i) ∨
    (c ∉ V ∧ ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run V objective g x v t →
      ∀ T, FirstHit x c T → T ≤ N)) := by
  let V := (convexHull ℝ A).extremePoints ℝ
  have hf : V.Finite := fin.subset extremePoints_convexHull_subset
  have heq : convexHull ℝ V = convexHull ℝ A := vertex_hull fin
  have hop : IsMinOn objective (convexHull ℝ V) c := heq.symm ▸ opt
  have hg : (fun p : E ↦ (fderiv ℝ objective p).toLinearMap) = derivative :=
    funext fderiv_objective
  rw [hg]
  refine ⟨fun _ hz ↦ run_exists hf (heq.symm ▸ hz), ?_⟩
  by_cases hv : c ∈ V
  · have hv' : c ∈ (convexHull ℝ V).extremePoints ℝ := by rw [heq]; exact hv
    exact Or.inl ⟨hv, vertex_case hf hv' hop⟩
  · exact Or.inr ⟨hv, finite_horizon hf (heq.symm ▸ hc) hv hop⟩

end Quadratic

end FW
