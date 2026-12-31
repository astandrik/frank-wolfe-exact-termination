import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Frank–Wolfe termination at an exposed vertex

The oracle selects a single atom, with no convention for ties. The line search is exact.
The curvature assumptions are two first-order bounds on the feasible set alone.

* `FW.finite_hit` proves termination under compactness, continuity and uniqueness.
* `FW.logarithmic_hit` gives the explicit bound for positive lower curvature.
* `FW.geometric_error` and `FW.absolute_geometric` control absolute error uniformly.

For the logarithmic estimate, `FW.Exposes.interval` propagates a linear inequality along
all steps before the final atom. `FW.Exposes.contract` uses it to contract the excess
above a fixed pre-hit value. The estimate never assumes strict complementarity.
-/

set_option autoImplicit false

namespace FW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order curvature bounds and a minimizing atom on a bounded convex hull. -/
structure Problem (A : Set E) (f : E → ℝ) (g : E → E →ₗ[ℝ] ℝ)
    (c : E) (μ L D : ℝ) : Prop where
  atom : c ∈ A
  mu_nonneg : 0 ≤ μ
  mu_le : μ ≤ L
  smooth_pos : 0 < L
  diam_pos : 0 < D
  diam : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖y - x‖ ≤ D
  optimal : ∀ x ∈ convexHull ℝ A, f c ≤ f x
  lower : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A,
    f x + g x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y
  upper : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A,
    f y ≤ f x + g x (y - x) + L / 2 * ‖y - x‖ ^ 2

/-- Normalized exposing functional, independent of the objective's gradient. -/
structure Exposes (A : Set E) (c : E) (h : E →ₗ[ℝ] ℝ) (D H : ℝ) : Prop where
  pos : 0 < H
  scale : 1 ≤ D * H
  bound : ∀ z, |h z| ≤ H * ‖z‖
  separates : ∀ v ∈ A, v ≠ c → 1 ≤ h (v - c)

/-- An exact run, with iterates `x`, selected atoms `v` and fractions `t`. -/
structure Run (A : Set E) (f : E → ℝ) (g : E → E →ₗ[ℝ] ℝ)
    (x v : ℕ → E) (t : ℕ → ℝ) : Prop where
  start : x 0 ∈ convexHull ℝ A
  atom : ∀ i, v i ∈ A
  oracle : ∀ i, ∀ w ∈ A, g (x i) (v i) ≤ g (x i) w
  fraction : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1
  step : ∀ i, x (i + 1) = (1 - t i) • x i + t i • v i
  search : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, f (x (i + 1)) ≤ f ((1 - s) • x i + s • v i)

/-- First exact hitting time. -/
def FirstHit (x : ℕ → E) (c : E) (T : ℕ) : Prop := x T = c ∧ ∀ i < T, x i ≠ c

/-- The bound's dimensionless parameter. -/
noncomputable def condition (μ L D H : ℝ) : ℝ := L / μ * D ^ 2 * H ^ 2

/-- The logarithmic time bound for a starting distance `r > 0`. -/
noncomputable def timeBound (μ L D H r : ℝ) : ℝ :=
  let K := condition μ L D H
  (⌈16 * K⌉₊ : ℝ) + 2 + (2 * Real.log K + 4 * Real.log (D / r)) /
    (-Real.log (1 - 1 / (4 * K)))

variable {A : Set E} {f : E → ℝ} {g : E → E →ₗ[ℝ] ℝ} {c : E}
  {μ L D H : ℝ} {h : E →ₗ[ℝ] ℝ} {x v : ℕ → E} {t : ℕ → ℝ}

private lemma mix_sub (p q z : E) {a b : ℝ} (hab : a + b = 1) :
    a • p + b • q - z = a • (p - z) + b • (q - z) := by
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]

private lemma mix_delta (x z : E) (s : ℝ) :
    (1 - s) • x + s • z - x = s • (z - x) := by
  rw [mix_sub x z x (sub_add_cancel 1 s), sub_self, smul_zero, zero_add]

private lemma eval_mix (ℓ : E →ₗ[ℝ] ℝ) (p q z : E) (s : ℝ) :
    ℓ ((1 - s) • p + s • q - z) = (1 - s) * ℓ (p - z) + s * ℓ (q - z) := by
  rw [mix_sub p q z (sub_add_cancel 1 s), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma mix_mem {p q : E} (hp : p ∈ convexHull ℝ A) (hq : q ∈ convexHull ℝ A)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) • p + s • q ∈ convexHull ℝ A :=
  convex_convexHull ℝ A hp hq (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

lemma Problem.feasible (P : Problem A f g c μ L D) : c ∈ convexHull ℝ A :=
  subset_convexHull ℝ A P.atom

lemma Run.atom_mem (R : Run A f g x v t) (i : ℕ) : v i ∈ convexHull ℝ A :=
  subset_convexHull ℝ A (R.atom i)

lemma Run.feasible (R : Run A f g x v t) (i : ℕ) : x i ∈ convexHull ℝ A := by
  induction i with
  | zero => exact R.start
  | succ i ih =>
    rw [R.step i]
    exact mix_mem ih (R.atom_mem i) (R.fraction i)

lemma Run.nonincrease (R : Run A f g x v t) (i : ℕ) : f (x (i + 1)) ≤ f (x i) := by
  simpa using R.search i 0 ⟨le_rfl, zero_le_one⟩

lemma Run.compare_atom (R : Run A f g x v t) (i : ℕ) : f (x (i + 1)) ≤ f (v i) := by
  simpa using R.search i 1 ⟨zero_le_one, le_rfl⟩

/-- A uniform quadratic upper bound valid at every trial fraction. -/
lemma Problem.trial (P : Problem A f g c μ L D) {p q : E}
    (hp : p ∈ convexHull ℝ A) (hq : q ∈ convexHull ℝ A)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    f ((1 - s) • p + s • q) ≤ f p + s * g p (q - p) + (L * D ^ 2) / 2 * s ^ 2 := by
  refine (P.upper p hp _ (mix_mem hp hq hs)).trans ?_
  rw [mix_delta, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hsquare := (sq_le_sq₀ (norm_nonneg _) P.diam_pos.le).mpr (P.diam p hp q hq)
  have hfactor := mul_nonneg P.smooth_pos.le (sq_nonneg s)
  linarith only [mul_le_mul_of_nonneg_left hsquare hfactor]

private lemma nonneg_of_trials {a b : ℝ} (hb : 0 < b)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s * a + b / 2 * s ^ 2) : 0 ≤ a := by
  by_contra! ha
  let s := min 1 (-a / b)
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hb)
  have hl : s * b ≤ -a := (le_div_iff₀ hb).mp (min_le_right _ _)
  have hneg : a + s * b / 2 < 0 := by linarith
  linarith only [h s ⟨hs.le, min_le_left _ _⟩, mul_neg_of_pos_of_neg hs hneg]

/-- The minimizing atom satisfies the first-order condition on every feasible ray. -/
lemma Problem.stationary (P : Problem A f g c μ L D) {p : E} (hp : p ∈ convexHull ℝ A) :
    0 ≤ g c (p - c) := by
  apply nonneg_of_trials (mul_pos P.smooth_pos (pow_pos P.diam_pos 2))
  intro s hs
  linarith only [P.optimal _ (mix_mem P.feasible hp hs), P.trial P.feasible hp hs]

lemma Problem.growth (P : Problem A f g c μ L D) {p : E} (hp : p ∈ convexHull ℝ A) :
    μ / 2 * ‖p - c‖ ^ 2 ≤ f p - f c := by
  linarith only [P.stationary hp, P.lower c P.feasible p hp]

lemma Problem.unique (P : Problem A f g c μ L D) (hμ : 0 < μ)
    (p : E) (hp : p ∈ convexHull ℝ A) (heq : f p = f c) : p = c := by
  by_contra hne
  have hnorm := norm_sub_pos_iff.mpr hne
  have hpos : 0 < μ / 2 * ‖p - c‖ ^ 2 := by positivity
  linarith only [hpos, heq, P.growth hp]

/-- The Frank–Wolfe gap of the chosen atom at an iterate. -/
noncomputable def gap (g : E → E →ₗ[ℝ] ℝ) (x v : ℕ → E) (i : ℕ) : ℝ :=
  g (x i) (x i - v i)

lemma Problem.gap_lower (P : Problem A f g c μ L D) (R : Run A f g x v t) (i : ℕ) :
    f (x i) - f c + μ / 2 * ‖x i - c‖ ^ 2 ≤ gap g x v i := by
  have hi := P.lower _ (R.feasible i) c P.feasible
  rw [norm_sub_rev, map_sub] at hi
  rw [gap, map_sub]
  linarith only [hi, R.oracle i c P.atom]

lemma Problem.gap_growth (P : Problem A f g c μ L D) (R : Run A f g x v t) (i : ℕ) :
    μ * ‖x i - c‖ ^ 2 ≤ gap g x v i := by
  linarith only [P.gap_lower R i, P.growth (R.feasible i)]

lemma Problem.compare (P : Problem A f g c μ L D) (R : Run A f g x v t) (i : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    f (x (i + 1)) ≤ f (x i) - s * gap g x v i + (L * D ^ 2) / 2 * s ^ 2 := by
  refine (R.search i s hs).trans ?_
  have htrial := P.trial (R.feasible i) (R.atom_mem i) hs
  rw [← neg_sub (x i) (v i), map_neg, mul_neg, ← sub_eq_add_neg] at htrial
  exact htrial

lemma Problem.recurrence (P : Problem A f g c μ L D) (R : Run A f g x v t) (i : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    f (x (i + 1)) - f c ≤
      (1 - s) * (f (x i) - f c) + (L * D ^ 2) / 2 * s ^ 2 := by
  have hμ := mul_nonneg (div_nonneg P.mu_nonneg (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖x i - c‖)
  have hgap : f (x i) - f c ≤ gap g x v i := by linarith only [P.gap_lower R i, hμ]
  linarith only [P.compare R i hs, mul_le_mul_of_nonneg_left hgap hs.1]

lemma Problem.energy_half (P : Problem A f g c μ L D) (R : Run A f g x v t) {i : ℕ}
    (hi : 1 ≤ i) : f (x i) - f c ≤ L * D ^ 2 / 2 := by
  obtain _ | n := i
  · exact (by omega : False).elim
  simpa using P.recurrence R n (s := 1) ⟨zero_le_one, le_rfl⟩

private lemma rate_step {B e e' n : ℝ} (hB : 0 < B) (hn : 0 ≤ n)
    (he : e ≤ 2 * B / (n + 2))
    (hs : e' ≤ (1 - 2 / (n + 2)) * e + B / 2 * (2 / (n + 2)) ^ 2) :
    e' ≤ 2 * B / (n + 1 + 2) := by
  have hfac : 0 ≤ 1 - 2 / (n + 2) := sub_nonneg.mpr <|
    (div_le_one (by positivity)).mpr (by linarith)
  calc
    e' ≤ (1 - 2 / (n + 2)) * (2 * B / (n + 2)) + B / 2 * (2 / (n + 2)) ^ 2 := by
      linarith only [hs, mul_le_mul_of_nonneg_left he hfac]
    _ ≤ 2 * B / (n + 1 + 2) := by
      field_simp
      nlinarith

/-- The usual absolute error bound needs no estimate on the initial objective value. -/
lemma Problem.energy_le (P : Problem A f g c μ L D) (R : Run A f g x v t) {i : ℕ}
    (hi : 1 ≤ i) : f (x i) - f c ≤ 2 * (L * D ^ 2) / ((i : ℝ) + 2) := by
  have hB := mul_pos P.smooth_pos (pow_pos P.diam_pos 2)
  induction i, hi using Nat.le_induction with
  | base =>
    rw [Nat.cast_one]
    linarith only [P.energy_half R (le_refl 1), hB]
  | succ i hi ih =>
    have hs : 2 / ((i : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    rw [Nat.cast_add, Nat.cast_one]
    exact rate_step hB (Nat.cast_nonneg i) ih (P.recurrence R i hs)

/-- On the whole hull the exposing price bounds the distance from below. -/
lemma Exposes.distance (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    {z : E} (hz : z ∈ convexHull ℝ A) : ‖z - c‖ ≤ D * h (z - c) := by
  suffices convexHull ℝ A ⊆ {y | ‖y - c‖ ≤ D * h (y - c)} from this hz
  apply convexHull_min
  · intro y hy
    change ‖y - c‖ ≤ D * h (y - c)
    by_cases hye : y = c
    · simp [hye]
    have hdiam := P.diam c P.feasible y (subset_convexHull ℝ A hy)
    exact hdiam.trans (le_mul_of_one_le_right P.diam_pos.le (S.separates y hy hye))
  · intro p hp q hq a b ha hb hab
    change ‖p - c‖ ≤ D * h (p - c) at hp
    change ‖q - c‖ ≤ D * h (q - c) at hq
    change ‖a • p + b • q - c‖ ≤ D * h (a • p + b • q - c)
    rw [mix_sub p q c hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

lemma Problem.hit_of_atom (P : Problem A f g c μ L D) (R : Run A f g x v t)
    (huniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c)
    {i : ℕ} (hv : v i = c) : x (i + 1) = c := by
  apply huniq _ (R.feasible _)
  exact le_antisymm (by simpa [hv] using R.compare_atom i) (P.optimal _ (R.feasible _))

lemma Exposes.price_before (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (huniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c)
    {i : ℕ} (hbefore : ∀ j ≤ i, x j ≠ c) :
    ‖x 0 - c‖ ≤ D * h (x i - c) := by
  induction i with
  | zero => exact S.distance P R.start
  | succ i ih =>
    have hi := ih fun j hj ↦ hbefore j (Nat.le_succ_of_le hj)
    have hne : v i ≠ c := fun he ↦ hbefore _ le_rfl (P.hit_of_atom R huniq he)
    have hv : ‖x 0 - c‖ ≤ D * h (v i - c) :=
      (P.diam _ P.feasible _ R.start).trans
        (le_mul_of_one_le_right P.diam_pos.le (S.separates _ (R.atom i) hne))
    rw [R.step, eval_mix]
    linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (R.fraction i).2),
      mul_le_mul_of_nonneg_left hv (R.fraction i).1]

/-- Before the first hit the trajectory stays away from the minimizer. -/
lemma Exposes.distance_before (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (huniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c)
    {i : ℕ} (hbefore : ∀ j ≤ i, x j ≠ c) :
    ‖x 0 - c‖ / (D * H) ≤ ‖x i - c‖ := by
  rw [div_le_iff₀ (mul_pos P.diam_pos S.pos)]
  have hh := (le_abs_self _).trans (S.bound (x i - c))
  linarith only [S.price_before P R huniq hbefore, mul_le_mul_of_nonneg_left hh P.diam_pos.le]

private lemma first_of_floor (P : Problem A f g c μ L D) (R : Run A f g x v t)
    {δ : ℝ} (hδ : 0 < δ) (hfloor : ∀ i, (∀ j ≤ i, x j ≠ c) → δ ≤ f (x i) - f c) :
    ∃ T, FirstHit x c T := by
  classical
  suffices h : ∃ n, x n = c from ⟨Nat.find h, Nat.find_spec h, fun _ ↦ Nat.find_min h⟩
  by_contra! h
  obtain ⟨i, hi⟩ := exists_nat_gt (2 * (L * D ^ 2) / δ)
  have hsmall : 2 * (L * D ^ 2) / (↑(i + 1 : ℕ) + 2) < δ := by
    rw [div_lt_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    linarith only [(div_lt_iff₀ hδ).mp hi, hδ]
  exact (not_lt_of_ge ((hfloor (i + 1) (fun j _ ↦ h j)).trans
    (P.energy_le R (Nat.succ_pos i)))) hsmall

/-- Finite hitting for a unique optimum, including the merely convex case.
Compactness and continuity are used only for the sublevel separation. -/
theorem finite_hit (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (R : Run A f g x v t) (hcompact : IsCompact (convexHull ℝ A))
    (hcont : ContinuousOn f (convexHull ℝ A))
    (huniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c) :
    ∃ T, FirstHit x c T := by
  by_cases hstart : x 0 = c
  · exact ⟨0, hstart, by simp⟩
  let r := ‖x 0 - c‖ / (D * H)
  have hr : 0 < r := div_pos (norm_sub_pos_iff.mpr hstart) (mul_pos P.diam_pos S.pos)
  let F := {z : E | r ≤ ‖z - c‖}
  have hcl : IsClosed F :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hmem : x 0 ∈ convexHull ℝ A ∩ F :=
    ⟨R.start, S.distance_before P R huniq (by simpa using hstart)⟩
  obtain ⟨z, hz, hmin⟩ := (hcompact.inter_right hcl).exists_isMinOn
    ⟨_, hmem⟩ (hcont.mono Set.inter_subset_left)
  have hpos : 0 < f z - f c := by
    apply sub_pos.mpr
    refine (P.optimal z hz.1).lt_of_ne ?_
    intro he
    have hzc := huniq z hz.1 he.symm
    have hzr : r ≤ ‖z - c‖ := hz.2
    simp [hzc] at hzr
    exact hr.not_ge hzr
  apply first_of_floor P R hpos
  intro i hi
  have hle : f z ≤ f (x i) := hmin ⟨R.feasible i, S.distance_before P R huniq hi⟩
  exact sub_le_sub hle le_rfl

/-- Strong convexity supplies the required separation directly. -/
theorem strong_finite_hit (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (R : Run A f g x v t) (hμ : 0 < μ) : ∃ T, FirstHit x c T := by
  by_cases hstart : x 0 = c
  · exact ⟨0, hstart, by simp⟩
  have hr := div_pos (norm_sub_pos_iff.mpr hstart) (mul_pos P.diam_pos S.pos)
  have hhalf : 0 < μ / 2 := by positivity
  apply first_of_floor P R (mul_pos hhalf (pow_pos hr 2))
  intro i hi
  exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr
    (S.distance_before P R (P.unique hμ) hi)) hhalf.le).trans (P.growth (R.feasible i))

/-- The unit trial and the first-step bound suffice to bound the current gap. -/
lemma Problem.gap_le (P : Problem A f g c μ L D) (R : Run A f g x v t)
    {i : ℕ} (hi : 1 ≤ i) : gap g x v i ≤ L * D ^ 2 := by
  linarith only [P.compare R i (s := 1) ⟨zero_le_one, le_rfl⟩,
    P.energy_half R hi, P.optimal _ (R.feasible (i + 1))]

/-- Descent estimate (A). No hypothesis on the location of the line minimum is needed. -/
lemma Problem.descent (P : Problem A f g c μ L D) (R : Run A f g x v t)
    {i : ℕ} (hi : 1 ≤ i) :
    gap g x v i ^ 2 / (2 * (L * D ^ 2)) ≤ f (x i) - f (x (i + 1)) := by
  have hB := mul_pos P.smooth_pos (pow_pos P.diam_pos 2)
  have hgap := (mul_nonneg P.mu_nonneg (sq_nonneg _)).trans (P.gap_growth R i)
  let s := gap g x v i / (L * D ^ 2)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hgap hB.le, (div_le_one hB).mpr (P.gap_le R hi)⟩
  have heq : s * gap g x v i - (L * D ^ 2) / 2 * s ^ 2 =
      gap g x v i ^ 2 / (2 * (L * D ^ 2)) := by
    dsimp [s]
    have hL := P.smooth_pos
    have hD := P.diam_pos
    field_simp
    ring
  linarith only [heq, P.compare R i hs]

lemma Exposes.condition_ge (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (hμ : 0 < μ) : 1 ≤ condition μ L D H := by
  have hk := (one_le_div hμ).mpr P.mu_le
  have hdh : 1 ≤ (D * H) ^ 2 := one_le_pow₀ S.scale
  rw [condition, mul_assoc, ← mul_pow]
  exact hk.trans (le_mul_of_one_le_right (zero_le_one.trans hk) hdh)

private lemma close_of_rate {μ L D H r n : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hD : 0 < D) (hH : 0 < H) (hr : 0 ≤ r) (hn : 16 * condition μ L D H ≤ n)
    (he : μ / 2 * r ^ 2 ≤ 2 * (L * D ^ 2) / (n + 2)) :
    H * r ≤ 1 / 2 := by
  have hk : 0 < condition μ L D H := by unfold condition; positivity
  have hsmall : μ / 2 * r ^ 2 ≤ μ / (8 * H ^ 2) := by
    calc
      _ ≤ 2 * (L * D ^ 2) / (n + 2) := he
      _ ≤ 2 * (L * D ^ 2) / (16 * condition μ L D H) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by unfold condition; field_simp; ring
  apply (sq_le_sq₀ (mul_nonneg hH.le hr) (by norm_num)).mp
  apply le_of_mul_le_mul_left _ hμ
  linarith only [(le_div_iff₀ (by positivity : 0 < 8 * H ^ 2)).mp hsmall]

lemma Exposes.close (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {i : ℕ}
    (hi : ⌈16 * condition μ L D H⌉₊ ≤ i) : H * ‖x i - c‖ ≤ 1 / 2 := by
  have hK := S.condition_ge P hμ
  have hi' : 1 ≤ i :=
    (Nat.ceil_pos.mpr (by linarith : 0 < 16 * condition μ L D H)).trans_le hi
  have hn := (Nat.le_ceil (16 * condition μ L D H)).trans (Nat.cast_le.mpr hi)
  exact close_of_rate hμ P.smooth_pos P.diam_pos S.pos (norm_nonneg _) hn
    ((P.growth (R.feasible i)).trans (P.energy_le R hi'))

private lemma Run.propagate (R : Run A f g x v t) (ℓ : E →ₗ[ℝ] ℝ) {i k : ℕ}
    (hik : i ≤ k) (hatom : ∀ j, i ≤ j → j < k → 0 ≤ ℓ (v j - x i)) :
    0 ≤ ℓ (x k - x i) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [R.step, eval_mix]
    have hprev := ih fun n hn hnj ↦ hatom n hn (Nat.lt_succ_of_lt hnj)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (R.fraction j).2) hprev)
      (mul_nonneg (R.fraction j).1 (hatom j hij (Nat.lt_succ_self j)))

/-- A single linear functional controls the whole interval.
The comparison is anchored at `x i`, so no path-length estimate is necessary. -/
lemma Exposes.interval (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) {i k : ℕ} (hik : i ≤ k) (hclose : H * ‖x i - c‖ ≤ 1 / 2)
    (hother : ∀ j, i ≤ j → j < k → v j ≠ c) :
    0 ≤ g (x i) (x k - x i) + 2 * gap g x v i * h (x k - x i) := by
  let G := gap g x v i
  have hG : 0 ≤ G := (mul_nonneg P.mu_nonneg (sq_nonneg _)).trans (P.gap_growth R i)
  let ℓ := g (x i) + (2 * G) • h
  change 0 ≤ ℓ (x k - x i)
  apply R.propagate ℓ hik
  intro j hij hjk
  have hsep := S.separates (v j) (R.atom j) (hother j hij hjk)
  have hprice := ((le_abs_self _).trans (S.bound (x i - c))).trans hclose
  have hdir : 1 / 2 ≤ h (v j - x i) := by
    rw [map_sub] at hsep hprice ⊢
    linarith
  have hg : -G ≤ g (x i) (v j - x i) := by
    unfold G gap
    rw [map_sub, map_sub]
    linarith only [R.oracle i (v j) (R.atom j)]
  change 0 ≤ g (x i) (v j - x i) + 2 * G * h (v j - x i)
  linarith only [hg, mul_le_mul_of_nonneg_left hdir hG]

/-- Estimate (B), with the denominator cleared. The last atom used is `v (k - 1)`. -/
lemma Exposes.drop_le (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) {i k : ℕ} (hik : i ≤ k) (hclose : H * ‖x i - c‖ ≤ 1 / 2)
    (hother : ∀ j, i ≤ j → j < k → v j ≠ c) :
    μ * (f (x i) - f (x k)) ≤ 2 * H ^ 2 * gap g x v i ^ 2 := by
  have hG := (mul_nonneg P.mu_nonneg (sq_nonneg _)).trans (P.gap_growth R i)
  have hprice := (le_abs_self _).trans (S.bound (x k - x i))
  have h₁ : f (x i) - f (x k) ≤
      2 * H * gap g x v i * ‖x k - x i‖ - μ / 2 * ‖x k - x i‖ ^ 2 := by
    linarith only [P.lower _ (R.feasible i) _ (R.feasible k),
      S.interval P R hik hclose hother, mul_le_mul_of_nonneg_left hprice hG]
  linarith only [mul_le_mul_of_nonneg_left h₁ P.mu_nonneg,
    sq_nonneg (μ * ‖x k - x i‖ - 2 * H * gap g x v i)]

private lemma contract_of_drop {a b z G : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hD : 0 < D) (hH : 0 < H) (hdrop : μ * (a - z) ≤ 2 * H ^ 2 * G ^ 2)
    (hdesc : G ^ 2 / (2 * (L * D ^ 2)) ≤ a - b) :
    b - z ≤ (1 - 1 / (4 * condition μ L D H)) * (a - z) := by
  have hmain : (a - z) / (4 * condition μ L D H) ≤ a - b := by
    have heq : (a - z) / (4 * condition μ L D H) =
        μ * (a - z) / (4 * H ^ 2 * (L * D ^ 2)) := by
      unfold condition
      field_simp
    rw [heq, div_le_iff₀ (by positivity)]
    have h₁ := (div_le_iff₀ (by positivity : 0 < 2 * (L * D ^ 2))).mp hdesc
    linarith only [hdrop, mul_le_mul_of_nonneg_left h₁ (sq_nonneg H)]
  rw [← mul_one_div (a - z)] at hmain
  linarith only [hmain]

/-- Contraction of the excess above the value at any fixed pre-hit endpoint. -/
lemma Exposes.contract (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {i k : ℕ}
    (hi : ⌈16 * condition μ L D H⌉₊ ≤ i) (hik : i ≤ k)
    (hbefore : ∀ j ≤ k, x j ≠ c) :
    f (x (i + 1)) - f (x k) ≤
      (1 - 1 / (4 * condition μ L D H)) * (f (x i) - f (x k)) := by
  have hK := S.condition_ge P hμ
  have hi' : 1 ≤ i :=
    (Nat.ceil_pos.mpr (by linarith : 0 < 16 * condition μ L D H)).trans_le hi
  have hother : ∀ j, i ≤ j → j < k → v j ≠ c :=
    fun j _ hj he ↦ hbefore (j + 1) hj (P.hit_of_atom R (P.unique hμ) he)
  exact contract_of_drop hμ P.smooth_pos P.diam_pos S.pos
    (S.drop_le P R hik (S.close P R hμ hi) hother) (P.descent R hi')

lemma rate_bounds {K : ℝ} (hK : 1 ≤ K) :
    0 < 1 - 1 / (4 * K) ∧ 1 - 1 / (4 * K) < 1 := by
  have hk : 0 < 4 * K := by linarith
  exact ⟨sub_pos.mpr ((div_lt_one hk).mpr (by linarith)), sub_lt_self _ (by positivity)⟩

/-- Iterate the contraction while keeping the endpoint fixed. -/
lemma Exposes.geometric (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {k n : ℕ} (hbefore : ∀ j ≤ k, x j ≠ c)
    (hkn : ⌈16 * condition μ L D H⌉₊ + n ≤ k) :
    f (x (⌈16 * condition μ L D H⌉₊ + n)) - f (x k) ≤
      (1 - 1 / (4 * condition μ L D H)) ^ n * (L * D ^ 2 / 2) := by
  have hK := S.condition_ge P hμ
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_zero, one_mul]
    have hJ : 1 ≤ ⌈16 * condition μ L D H⌉₊ :=
      Nat.ceil_pos.mpr (by linarith)
    linarith only [P.energy_half R hJ, P.optimal _ (R.feasible k)]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc]
    have hin : ⌈16 * condition μ L D H⌉₊ + n ≤ k := Nat.le_of_succ_le hkn
    exact (S.contract P R hμ (Nat.le_add_right _ n) hin hbefore).trans
      (mul_le_mul_of_nonneg_left (ih hin) (rate_bounds hK).1.le)

private lemma normalize_last {r : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hD : 0 < D) (hH : 0 < H) (hr : 0 < r) :
    (condition μ L D H ^ 2 * (D / r) ^ 4)⁻¹ * (L * D ^ 2 / 2) =
      (μ * (r / (D * H)) ^ 2) ^ 2 / (2 * (L * D ^ 2)) := by
  unfold condition
  field_simp

/-- The last step before the fixed endpoint provides the lower bound for its excess. -/
lemma Exposes.last_drop (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i)
    (hbefore : ∀ j ≤ i, x j ≠ c) :
    (condition μ L D H ^ 2 * (D / ‖x 0 - c‖) ^ 4)⁻¹ * (L * D ^ 2 / 2) ≤
      f (x i) - f (x (i + 1)) := by
  have hr := norm_sub_pos_iff.mpr (hbefore 0 (Nat.zero_le _))
  have hr' := div_pos hr (mul_pos P.diam_pos S.pos)
  have hdis := S.distance_before P R (P.unique hμ) hbefore
  have hsq := (sq_le_sq₀ hr'.le (norm_nonneg _)).mpr hdis
  have hgap := (mul_le_mul_of_nonneg_left hsq hμ.le).trans (P.gap_growth R i)
  have hnonneg := mul_nonneg hμ.le (sq_nonneg (‖x 0 - c‖ / (D * H)))
  rw [normalize_last hμ P.smooth_pos P.diam_pos S.pos hr]
  apply le_trans _ (P.descent R hi)
  have hB := mul_pos P.smooth_pos (pow_pos P.diam_pos 2)
  exact div_le_div_of_nonneg_right
    ((sq_le_sq₀ hnonneg (hnonneg.trans hgap)).mpr hgap) (by positivity)

/-- A power inequality for every prefix avoiding the optimal atom. -/
lemma Exposes.prefix_power (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {n : ℕ}
    (hbefore : ∀ j ≤ ⌈16 * condition μ L D H⌉₊ + n + 1, x j ≠ c) :
    (condition μ L D H ^ 2 * (D / ‖x 0 - c‖) ^ 4)⁻¹ ≤
      (1 - 1 / (4 * condition μ L D H)) ^ n := by
  have hK := S.condition_ge P hμ
  have hJ : 1 ≤ ⌈16 * condition μ L D H⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hi := hJ.trans (Nat.le_add_right _ n)
  have hlast := S.last_drop P R hμ hi fun j hj ↦ hbefore j (Nat.le_succ_of_le hj)
  have hB := mul_pos P.smooth_pos (pow_pos P.diam_pos 2)
  exact le_of_mul_le_mul_right
    (hlast.trans (S.geometric P R hμ hbefore (Nat.le_succ _))) (by positivity)

private lemma log_of_power {K u : ℝ} {n : ℕ} (hK : 1 ≤ K) (hu : 0 < u)
    (hpow : (K ^ 2 * u ^ 4)⁻¹ ≤ (1 - 1 / (4 * K)) ^ n) :
    (n : ℝ) ≤ (2 * Real.log K + 4 * Real.log u) / (-Real.log (1 - 1 / (4 * K))) := by
  have hk := zero_lt_one.trans_le hK
  have hρ := rate_bounds hK
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [le_div_iff₀ (neg_pos.mpr (Real.log_neg hρ.1 hρ.2))]
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog]

/-- Explicit logarithmic bound on any first hitting time, with the constants of §4. -/
theorem logarithmic_bound (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (R : Run A f g x v t) (hμ : 0 < μ) (hstart : x 0 ≠ c) {T : ℕ}
    (hfirst : FirstHit x c T) : (T : ℝ) ≤ timeBound μ L D H ‖x 0 - c‖ := by
  let K := condition μ L D H
  let J := ⌈16 * K⌉₊
  let r := ‖x 0 - c‖
  have hr : 0 < r := norm_sub_pos_iff.mpr hstart
  have hK : 1 ≤ K := S.condition_ge P hμ
  have hratio : 1 ≤ D / r := (one_le_div hr).mpr (P.diam _ P.feasible _ R.start)
  change (T : ℝ) ≤ (J : ℝ) + 2 +
    (2 * Real.log K + 4 * Real.log (D / r)) / (-Real.log (1 - 1 / (4 * K)))
  by_cases hshort : T ≤ J + 2
  · have hρ := rate_bounds hK
    have hden := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
    have h₁ := Real.log_nonneg hK
    have h₂ := Real.log_nonneg hratio
    have ht : (T : ℝ) ≤ (J : ℝ) + 2 := by exact_mod_cast hshort
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hshort)
    have hbefore : ∀ j ≤ J + n + 1, x j ≠ c := fun j hj ↦ hfirst.2 j (by omega)
    have hlog := log_of_power hK (div_pos P.diam_pos hr) (S.prefix_power P R hμ hbefore)
    rw [hn, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add le_rfl hlog

/-- Every nonoptimal feasible start reaches the optimal vertex in logarithmic time.
The estimate is uniform over all exact vertex choices, including every tie. -/
theorem logarithmic_hit (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (R : Run A f g x v t) (hμ : 0 < μ) (hstart : x 0 ≠ c) :
    ∃ T, FirstHit x c T ∧ (T : ℝ) ≤ timeBound μ L D H ‖x 0 - c‖ := by
  obtain ⟨T, hT⟩ := strong_finite_hit P S R hμ
  exact ⟨T, hT, logarithmic_bound P S R hμ hstart hT⟩

/-- The fourth root of the contraction factor, for a uniform absolute error estimate. -/
noncomputable def decay (K : ℝ) : ℝ := √(√(1 - 1 / (4 * K)))

lemma decay_bounds {K : ℝ} (hK : 1 ≤ K) : 0 < decay K ∧ decay K < 1 := by
  obtain ⟨h₁, h₂⟩ := rate_bounds hK
  exact ⟨Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h₁),
    lt_of_not_ge fun h ↦ h₂.not_ge (Real.one_le_sqrt.mp (Real.one_le_sqrt.mp h))⟩

lemma decay_fourth {K : ℝ} (hK : 1 ≤ K) : decay K ^ 4 = 1 - 1 / (4 * K) := by
  rw [decay, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (rate_bounds hK).1.le]

private lemma distance_of_power {K r : ℝ} {n : ℕ} (hK : 1 ≤ K) (hD : 0 < D) (hr : 0 < r)
    (hpow : (K ^ 2 * (D / r) ^ 4)⁻¹ ≤ (1 - 1 / (4 * K)) ^ n) :
    r ≤ √K * D * decay K ^ n := by
  have hk := zero_lt_one.trans_le hK
  have hdec := (decay_bounds hK).1
  have hnormalized : r ^ 4 / (K ^ 2 * D ^ 4) ≤ (1 - 1 / (4 * K)) ^ n := by
    rw [← show (K ^ 2 * (D / r) ^ 4)⁻¹ = r ^ 4 / (K ^ 2 * D ^ 4) by field_simp]
    exact hpow
  have hroot : (√K) ^ 4 = K ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hk.le]
  apply (pow_le_pow_iff_left₀ hr.le (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, hroot, ← pow_mul, Nat.mul_comm n, pow_mul, decay_fourth hK,
    mul_comm (K ^ 2 * D ^ 4)]
  exact (div_le_iff₀ (by positivity)).mp hnormalized

/-- Every run has nonincreasing objective values, even after a hit. -/
lemma Run.antitone (R : Run A f g x v t) : Antitone (fun i ↦ f (x i)) :=
  antitone_nat_of_succ_le R.nonincrease

lemma Problem.stays (P : Problem A f g c μ L D) (R : Run A f g x v t)
    (huniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c) {i j : ℕ} (hij : i ≤ j)
    (hxi : x i = c) : x j = c := by
  apply huniq _ (R.feasible j)
  have hle : f (x j) ≤ f (x i) := R.antitone hij
  exact le_antisymm (hxi ▸ hle) (P.optimal _ (R.feasible j))

lemma Problem.error_linear (P : Problem A f g c μ L D) (R : Run A f g x v t)
    {M : ℝ} (hg : ∀ z, |g c z| ≤ M * ‖z‖) (i : ℕ) :
    f (x i) - f c ≤ (M + L / 2 * D) * ‖x 0 - c‖ := by
  have hle : f (x i) ≤ f (x 0) := R.antitone (Nat.zero_le i)
  have hg₀ := (le_abs_self _).trans (hg (x 0 - c))
  have hd := P.diam _ P.feasible _ R.start
  have hl := mul_nonneg P.smooth_pos.le (norm_nonneg (x 0 - c))
  linarith only [hle, hg₀, mul_le_mul_of_nonneg_left hd hl, P.upper _ P.feasible _ R.start]

/-- Surviving to index `i` forces the initial distance to be small. -/
lemma Exposes.initial_distance (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hμ : 0 < μ) {i : ℕ} (hi : x i ≠ c) :
    let K := condition μ L D H
    ‖x 0 - c‖ ≤ √K * D * decay K ^ (i - (⌈16 * K⌉₊ + 1)) := by
  let K := condition μ L D H
  let J := ⌈16 * K⌉₊
  have hK : 1 ≤ K := S.condition_ge P hμ
  have hbefore : ∀ j ≤ i, x j ≠ c :=
    fun _ hj he ↦ hi (P.stays R (P.unique hμ) hj he)
  have hr := norm_sub_pos_iff.mpr (hbefore 0 (Nat.zero_le i))
  change ‖x 0 - c‖ ≤ √K * D * decay K ^ (i - (J + 1))
  by_cases hshort : i ≤ J + 1
  · rw [Nat.sub_eq_zero_of_le hshort, pow_zero, mul_one]
    exact (P.diam _ P.feasible _ R.start).trans
      (le_mul_of_one_le_left P.diam_pos.le (Real.one_le_sqrt.mpr hK))
  · have hpre : ∀ j ≤ J + (i - (J + 1)) + 1, x j ≠ c :=
      fun j hj ↦ hbefore j (by omega)
    exact distance_of_power hK P.diam_pos hr (S.prefix_power P R hμ hpre)

private lemma shift_exponent {q C : ℝ} (hq : 0 < q) (hql : q < 1) (hC : 0 ≤ C)
    (i m : ℕ) : C * q ^ (i - m) ≤ C / q ^ m * q ^ i := by
  have hle := pow_le_pow_of_le_one hq.le hql.le (show i ≤ m + (i - m) by omega)
  calc
    C * q ^ (i - m) = C / q ^ m * q ^ (m + (i - m)) := by
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hq m).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Absolute error envelope for every start with explicit problem-dependent prefactor.
Only the gradient at the minimizer needs a specified norm bound. -/
theorem geometric_error (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (R : Run A f g x v t) (hμ : 0 < μ) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ z, |g c z| ≤ M * ‖z‖) (i : ℕ) :
    let K := condition μ L D H
    let J := ⌈16 * K⌉₊
    f (x i) - f c ≤ (M + L / 2 * D) * (√K * D) / decay K ^ (J + 1) * decay K ^ i := by
  let K := condition μ L D H
  let J := ⌈16 * K⌉₊
  have hK : 1 ≤ K := S.condition_ge P hμ
  have hrate := decay_bounds hK
  have hD := P.diam_pos
  have hL := P.smooth_pos
  have hC : 0 ≤ (M + L / 2 * D) * (√K * D) := by positivity
  apply le_trans _ (shift_exponent hrate.1 hrate.2 hC i (J + 1))
  by_cases hi : x i = c
  · rw [hi, sub_self]
    exact mul_nonneg hC (pow_nonneg hrate.1.le _)
  · rw [mul_assoc]
    exact (P.error_linear R hg i).trans
      (mul_le_mul_of_nonneg_left (S.initial_distance P R hμ hi) (by positivity))

/-- The absolute error decreases at a uniform geometric rate over all runs. -/
theorem absolute_geometric (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (hμ : 0 < μ) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ z, |g c z| ≤ M * ‖z‖) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (x v : ℕ → E) (t : ℕ → ℝ),
      Run A f g x v t → ∀ i, f (x i) - f c ≤ C * q ^ i := by
  let K := condition μ L D H
  let J := ⌈16 * K⌉₊
  have hK : 1 ≤ K := S.condition_ge P hμ
  obtain ⟨hpos, hlt⟩ := decay_bounds hK
  have hD := P.diam_pos
  have hL := P.smooth_pos
  have hk := zero_lt_one.trans_le hK
  exact ⟨(M + L / 2 * D) * (√K * D) / decay K ^ (J + 1), decay K, by positivity, hpos, hlt,
    fun _ _ _ R i ↦ geometric_error P S R hμ hM hg i⟩

end FW
