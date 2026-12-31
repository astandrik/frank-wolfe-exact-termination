import Vertex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A strictly convex quartic with slow finite termination

On one fixed tetrahedron every exact Frank–Wolfe run terminates. For the family
`start ε`, every choice of minimizing vertices takes at least `1 / (60 * ε ^ 2)` steps.
The ambient product uses the sup norm. The Euclidean gradient bound is proved separately.

* `vertices`, `hasFDerivAt_cost`, `gradient_lipschitz` verify the concrete data.
* `exists_run`, `finite`, `slow_hit` give existence, termination and the time lower bound.
* `no_uniform_log` and `no_absolute_geometric` show where the stronger estimates fail.
-/

set_option autoImplicit false

noncomputable section

namespace FW.Quartic

abbrev Point := ℝ × ℝ × ℝ

def plus : Point := (1, 1, 0)
def minus : Point := (-1, 1, 0)
def top : Point := (0, -1, 1)

def atoms : Set Point := {0, plus, minus, top}

def cost (p : Point) : ℝ := p.1 ^ 2 / 2 + (p.2.1 ^ 4 + p.2.2 ^ 4) / 4

def grad (p : Point) : Point →ₗ[ℝ] ℝ where
  toFun z := p.1 * z.1 + p.2.1 ^ 3 * z.2.1 + p.2.2 ^ 3 * z.2.2
  map_add' u v := by simp; ring
  map_smul' a u := by simp; ring

def start (ε : ℝ) : Point := (ε ^ 3, -ε, 2 * ε)

def expose : Point →ₗ[ℝ] ℝ where
  toFun z := z.2.1 + 2 * z.2.2
  map_add' u v := by simp; ring
  map_smul' a u := by simp; ring

lemma grad_apply (p z : Point) :
    grad p z = p.1 * z.1 + p.2.1 ^ 3 * z.2.1 + p.2.2 ^ 3 * z.2.2 := rfl

lemma finite_atoms : atoms.Finite :=
  (((Set.finite_singleton top).insert minus).insert plus).insert 0

lemma atom_cases {v : Point} (hv : v ∈ atoms) :
    v = 0 ∨ v = plus ∨ v = minus ∨ v = top := by
  simpa [atoms] using hv

lemma coord_le (p : Point) : |p.1| ≤ ‖p‖ ∧ |p.2.1| ≤ ‖p‖ ∧ |p.2.2| ≤ ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

lemma norm_le {p : Point} (hp : p ∈ convexHull ℝ atoms) : ‖p‖ ≤ 1 := by
  suffices convexHull ℝ atoms ⊆ {x | ‖x‖ ≤ 1} from this hp
  apply convexHull_min
  · intro v hv
    rcases atom_cases hv with rfl | rfl | rfl | rfl <;>
      norm_num [plus, minus, top, Prod.norm_def]
  · intro x hx y hy a b ha hb hab
    change ‖x‖ ≤ 1 at hx
    change ‖y‖ ≤ 1 at hy
    change ‖a • x + b • y‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
    linarith only [hab, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

lemma exposes : Exposes atoms 0 expose 2 3 where
  pos := by norm_num
  scale := by norm_num
  bound z := by
    change |z.2.1 + 2 * z.2.2| ≤ 3 * ‖z‖
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [(coord_le z).2.1, (coord_le z).2.2]
  separates v hv hne := by
    rcases atom_cases hv with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    all_goals norm_num [expose, plus, minus, top]

lemma continuous_cost : Continuous cost := by
  unfold cost
  fun_prop

lemma continuous_grad_apply (p : Point) : Continuous (grad p) := by
  change Continuous (fun z : Point ↦ p.1 * z.1 + p.2.1 ^ 3 * z.2.1 + p.2.2 ^ 3 * z.2.2)
  fun_prop

lemma cost_nonneg (p : Point) : 0 ≤ cost p := by unfold cost; positivity

@[simp] lemma cost_zero : cost 0 = 0 := by norm_num [cost]

lemma cost_unique (p : Point) (he : cost p = cost 0) : p = 0 := by
  rw [cost_zero, cost] at he
  have h₁ := sq_nonneg p.1
  have h₂ : 0 ≤ p.2.1 ^ 4 := by positivity
  have h₃ : 0 ≤ p.2.2 ^ 4 := by positivity
  ext
  · exact eq_zero_of_pow_eq_zero (n := 2) (by linarith)
  · exact eq_zero_of_pow_eq_zero (n := 4) (by linarith)
  · exact eq_zero_of_pow_eq_zero (n := 4) (by linarith)

private lemma fourth_remainder (u v : ℝ) :
    u ^ 4 / 4 + u ^ 3 * (v - u) + (v - u) ^ 4 / 12 ≤ v ^ 4 / 4 := by
  linarith only [sq_nonneg ((v - u) * (v + 2 * u))]

private lemma unit_sq {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 ≤ 1 := by
  simpa using (sq_le_sq.mpr (by simpa using hu : |u| ≤ |(1 : ℝ)|))

private lemma fourth_upper {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    v ^ 4 / 4 ≤ u ^ 4 / 4 + u ^ 3 * (v - u) + 3 / 2 * (v - u) ^ 2 := by
  have hu₂ := unit_sq hu
  have hv₂ := unit_sq hv
  have hsum : (v + u) ^ 2 + 2 * u ^ 2 ≤ 6 := by nlinarith [sq_nonneg (v - u)]
  linarith only [mul_le_mul_of_nonneg_right hsum (sq_nonneg (v - u))]

lemma remainder (p q : Point) :
    cost p + grad p (q - p) + (q.1 - p.1) ^ 2 / 2 +
      ((q.2.1 - p.2.1) ^ 4 + (q.2.2 - p.2.2) ^ 4) / 12 ≤ cost q := by
  simp only [grad_apply, cost, Prod.fst_sub, Prod.snd_sub]
  linarith only [fourth_remainder p.2.1 q.2.1, fourth_remainder p.2.2 q.2.2]

lemma lower (p q : Point) : cost p + grad p (q - p) ≤ cost q := by
  have h₁ := sq_nonneg (q.1 - p.1)
  have h₂ : 0 ≤ (q.2.1 - p.2.1) ^ 4 := by positivity
  have h₃ : 0 ≤ (q.2.2 - p.2.2) ^ 4 := by positivity
  linarith only [remainder p q, h₁, h₂, h₃]

lemma strict_lower {p q : Point} (hne : p ≠ q) : cost p + grad p (q - p) < cost q := by
  by_contra! hle
  have h₁ := sq_nonneg (q.1 - p.1)
  have h₂ : 0 ≤ (q.2.1 - p.2.1) ^ 4 := by positivity
  have h₃ : 0 ≤ (q.2.2 - p.2.2) ^ 4 := by positivity
  have h := remainder p q
  apply hne
  symm
  ext
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linarith))
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 4) (by linarith))
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 4) (by linarith))

/-- The polynomial is strictly convex even outside the tetrahedron. -/
theorem strict_convex {S : Set Point} (hS : Convex ℝ S) : StrictConvexOn ℝ S cost := by
  refine ⟨hS, ?_⟩
  intro x _ y _ hne a b ha hb hab
  let z := a • x + b • y
  have heq : a * grad z (x - z) + b * grad z (y - z) = 0 := by
    have hh : grad z z = a * grad z x + b * grad z y := by
      change grad z (a • x + b • y) = _
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [map_sub, map_sub]
    linarith only [hh, congrArg (fun w ↦ w * grad z z) hab]
  change cost z < a * cost x + b * cost y
  have hz : (a + b) * cost z = cost z := by rw [hab, one_mul]
  by_cases hzx : z = x
  · have hzy : z ≠ y := hzx ▸ hne
    linarith only [hz, heq, mul_le_mul_of_nonneg_left (lower z x) ha.le,
      mul_lt_mul_of_pos_left (strict_lower hzy) hb]
  · linarith only [hz, heq, mul_le_mul_of_nonneg_left (lower z y) hb.le,
      mul_lt_mul_of_pos_left (strict_lower hzx) ha]

lemma upper {p q : Point} (hp : p ∈ convexHull ℝ atoms) (hq : q ∈ convexHull ℝ atoms) :
    cost q ≤ cost p + grad p (q - p) + 7 / 2 * ‖q - p‖ ^ 2 := by
  have hu := fourth_upper ((coord_le p).2.1.trans (norm_le hp))
    ((coord_le q).2.1.trans (norm_le hq))
  have hv := fourth_upper ((coord_le p).2.2.trans (norm_le hp))
    ((coord_le q).2.2.trans (norm_le hq))
  have hs {u : ℝ} (hu : |u| ≤ ‖q - p‖) : u ^ 2 ≤ ‖q - p‖ ^ 2 := by
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
  obtain ⟨hx, hy, hz⟩ := coord_le (q - p)
  simp only [cost, grad_apply, Prod.fst_sub, Prod.snd_sub] at hx hy hz ⊢
  linarith only [hu, hv, hs hx, hs hy, hs hz]

lemma problem : Problem atoms cost grad 0 0 7 2 where
  atom := by simp [atoms]
  mu_nonneg := le_rfl
  mu_le := by norm_num
  smooth_pos := by norm_num
  diam_pos := by norm_num
  diam p hp q hq :=
    (norm_sub_le _ _).trans (by linarith only [norm_le hp, norm_le hq])
  optimal p _ := by rw [cost_zero]; exact cost_nonneg p
  lower p _ q _ := by simpa using lower p q
  upper _ hp _ hq := upper hp hq

variable {x v : ℕ → Point} {t : ℕ → ℝ} {ε : ℝ}

theorem finite (R : Run atoms cost grad x v t) : ∃ T, FirstHit x 0 T :=
  finite_hit problem exposes R (finite_atoms.isCompact_convexHull ℝ)
    continuous_cost.continuousOn (fun p _ ↦ cost_unique p)

lemma start_mem (hε : 0 < ε) (he : ε ≤ 1 / 10) : start ε ∈ convexHull ℝ atoms := by
  have hplus : plus ∈ convexHull ℝ atoms := subset_convexHull ℝ atoms (by simp [atoms])
  have hminus : minus ∈ convexHull ℝ atoms := subset_convexHull ℝ atoms (by simp [atoms])
  have htop : top ∈ convexHull ℝ atoms := subset_convexHull ℝ atoms (by simp [atoms])
  have hconv := convex_convexHull ℝ atoms
  have he₂ : ε ^ 2 ≤ 1 := by nlinarith
  have hp := hconv hplus hminus (show 0 ≤ (1 + ε ^ 2) / 2 by positivity)
    (show 0 ≤ (1 - ε ^ 2) / 2 by linarith) (by ring)
  have hq := hconv hp htop (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
  have hr := hconv hq problem.feasible (show 0 ≤ 3 * ε by positivity)
    (show 0 ≤ 1 - 3 * ε by linarith) (by ring)
  convert hr using 1
  ext <;> simp [start, plus, minus, top] <;> ring

lemma norm_start (hε : 0 < ε) (he : ε ≤ 1 / 10) : ‖start ε‖ = 2 * ε := by
  have hu : ε ^ 2 ≤ 1 := by nlinarith
  have hcu : ε ^ 3 ≤ 2 * ε := by linarith [mul_le_mul_of_nonneg_left hu hε.le]
  simp only [start, Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_of_pos hε,
    abs_of_pos (by positivity : 0 < ε ^ 3), abs_of_pos (by positivity : 0 < 2 * ε)]
  rw [max_eq_right (by linarith : ε ≤ 2 * ε), max_eq_right hcu]

lemma cost_start (hε : 0 < ε) (he : ε ≤ 1 / 10) : cost (start ε) ≤ 5 * ε ^ 4 := by
  have hu : ε ^ 2 ≤ 1 := by nlinarith
  have h₄ : 0 ≤ ε ^ 4 := by positivity
  simp only [start, cost]
  linarith only [h₄, mul_le_mul_of_nonneg_left hu h₄]

/-- Oracle and line-search minima exist, giving an infinite exact run from every start. -/
theorem exists_run (p : Point) (hp : p ∈ convexHull ℝ atoms) :
    ∃ (x v : ℕ → Point) (t : ℕ → ℝ), Run atoms cost grad x v t ∧ x 0 = p := by
  classical
  have oracle : ∀ z : Point, ∃ a ∈ atoms, ∀ w ∈ atoms, grad z a ≤ grad z w := by
    intro z
    obtain ⟨a, ha, hm⟩ := finite_atoms.isCompact.exists_isMinOn ⟨0, problem.atom⟩
      (continuous_grad_apply z).continuousOn
    exact ⟨a, ha, fun _ hw ↦ hm hw⟩
  choose a ha ha' using oracle
  have search : ∀ z : Point, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cost ((1 - u) • z + u • a z) ≤ cost ((1 - s) • z + s • a z) := by
    intro z
    have hc : Continuous (fun s : ℝ ↦ cost ((1 - s) • z + s • a z)) :=
      continuous_cost.comp (by fun_prop)
    obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
      hc.continuousOn
    exact ⟨u, hu, fun _ hs ↦ hm hs⟩
  choose u hu hu' using search
  let y := Nat.rec (motive := fun _ ↦ Point) p (fun _ z ↦ (1 - u z) • z + u z • a z)
  exact ⟨y, fun i ↦ a (y i), fun i ↦ u (y i),
    ⟨hp, fun i ↦ ha (y i), fun i ↦ ha' (y i), fun i ↦ hu (y i), fun _ ↦ rfl,
      fun i ↦ hu' (y i)⟩, rfl⟩

/-- The same curvature bounds hold on each search segment, where the output minimizes cost. -/
private lemma line_problem (R : Run atoms cost grad x v t) (i : ℕ) :
    Problem (segment ℝ (x i) (v i)) cost grad (x (i + 1)) 0 7 2 := by
  have hsub : convexHull ℝ (segment ℝ (x i) (v i)) ⊆ segment ℝ (x i) (v i) :=
    convexHull_min (Set.Subset.refl _) (convex_segment _ _)
  have hh := hsub.trans
    ((convex_convexHull ℝ atoms).segment_subset (R.feasible i) (R.atom_mem i))
  refine ⟨?_, problem.mu_nonneg, problem.mu_le, problem.smooth_pos, problem.diam_pos,
    fun p hp q hq ↦ problem.diam p (hh hp) q (hh hq), ?_,
    fun p hp q hq ↦ problem.lower p (hh hp) q (hh hq),
    fun p hp q hq ↦ problem.upper p (hh hp) q (hh hq)⟩
  · rw [segment_eq_image]
    exact ⟨t i, R.fraction i, (R.step i).symm⟩
  · intro p hp
    have hp' := hsub hp
    rw [segment_eq_image] at hp'
    obtain ⟨s, hs, rfl⟩ := hp'
    exact R.search i s hs

lemma self_price (p : Point) :
    grad p p = p.1 ^ 2 + p.2.1 ^ 4 + p.2.2 ^ 4 := by rw [grad_apply]; ring

lemma self_nonneg (p : Point) : 0 ≤ grad p p := by rw [self_price]; positivity

/-- When the selected price is negative, exact search moves and the final directional
derivative towards the atom vanishes. This also holds at a full step. -/
lemma line_stationary (R : Run atoms cost grad x v t) {i : ℕ}
    (hneg : grad (x i) (v i) < 0) :
    0 < t i ∧ grad (x (i + 1)) (v i) = grad (x (i + 1)) (x (i + 1)) := by
  let ℓ := grad (x (i + 1))
  have P := line_problem R i
  have hv : 0 ≤ ℓ (v i - x (i + 1)) :=
    P.stationary (subset_convexHull ℝ _ (right_mem_segment ℝ (x i) (v i)))
  have hx : 0 ≤ ℓ (x i - x (i + 1)) :=
    P.stationary (subset_convexHull ℝ _ (left_mem_segment ℝ (x i) (v i)))
  rw [map_sub] at hv hx
  have ht : 0 < t i := by
    refine (R.fraction i).1.lt_of_ne ?_
    intro hzero
    have hstep : x (i + 1) = x i := by simpa [← hzero] using R.step i
    unfold ℓ at hv
    rw [hstep] at hv
    linarith only [hneg, hv, self_nonneg (x i)]
  have heq := congrArg ℓ (R.step i)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
  refine ⟨ht, le_antisymm (le_of_mul_le_mul_left ?_ ht) (sub_nonneg.mp hv)⟩
  change t i * ℓ (v i) ≤ t i * ℓ (x (i + 1))
  linarith only [heq, mul_nonneg (sub_nonneg.mpr (R.fraction i).2) hx]

lemma third_nonneg (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (i : ℕ) : 0 ≤ (x i).2.2 := by
  induction i with
  | zero => rw [hstart]; change 0 ≤ 2 * ε; positivity
  | succ i ih =>
    have hv : 0 ≤ (v i).2.2 := by
      rcases atom_cases (R.atom i) with hv | hv | hv | hv <;>
        norm_num [hv, plus, minus, top]
    rw [R.step i]
    change 0 ≤ (1 - t i) * (x i).2.2 + t i * (v i).2.2
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (R.fraction i).2) ih)
      (mul_nonneg (R.fraction i).1 hv)

/-- While the second coordinate is negative, the chosen atom lies in the horizontal pair
and its first coordinate opposes that of the state. -/
lemma oracle_pair (R : Run atoms cost grad x v t) {i : ℕ}
    (hy : (x i).2.1 < 0) (hz : 0 ≤ (x i).2.2) :
    grad (x i) (v i) < 0 ∧
    ∃ σ : ℝ, v i = (σ, 1, 0) ∧ |σ| = 1 ∧ σ * (x i).1 ≤ 0 := by
  have hp := R.oracle i plus (by simp [atoms])
  have hm := R.oracle i minus (by simp [atoms])
  have hpair : grad (x i) (v i) ≤ (x i).2.1 ^ 3 := by
    simp only [plus, minus, grad_apply] at hp hm ⊢
    linarith only [hp, hm]
  have hneg : (x i).2.1 ^ 3 < 0 := by
    linarith only [pow_pos (neg_pos.mpr hy) 3]
  have hv := hpair.trans_lt hneg
  refine ⟨hv, ?_⟩
  rcases atom_cases (R.atom i) with he | he | he | he
  · simp [he] at hv
  · refine ⟨1, he, abs_one, ?_⟩
    rw [he, grad_apply] at hpair
    unfold plus at hpair
    linarith only [hpair]
  · refine ⟨-1, he, by norm_num, ?_⟩
    rw [he, grad_apply] at hpair
    unfold minus at hpair
    linarith only [hpair]
  · rw [he, grad_apply] at hv
    unfold top at hv
    linarith only [hneg, pow_nonneg hz 3, hv]

lemma small_cost (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) (i : ℕ) : cost (x i) ≤ 5 * ε ^ 4 := by
  have hle : cost (x i) ≤ cost (x 0) := R.antitone (Nat.zero_le _)
  rw [hstart] at hle
  exact hle.trans (cost_start hε he)

lemma small_self {p : Point} (hcost : cost p ≤ 5 * ε ^ 4) : grad p p ≤ 20 * ε ^ 4 := by
  rw [self_price]
  unfold cost at hcost
  linarith only [hcost, sq_nonneg p.1]

lemma small_second {p : Point} (hcost : cost p ≤ 5 * ε ^ 4) (hε : 0 < ε) :
    |p.2.1| ≤ 17 / 8 * ε := by
  have hself := small_self hcost
  rw [self_price] at hself
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ p.2.1 ^ 4)]
  have hz : 0 ≤ p.2.2 ^ 4 := by positivity
  linarith only [hself, hz, sq_nonneg p.1, pow_pos hε 4]

private lemma small_first {p : Point} {σ : ℝ} (hσ : |σ| = 1)
    (hcost : cost p ≤ 5 * ε ^ 4) (hε : 0 < ε) (he : ε ≤ 1 / 10)
    (hstat : grad p (σ, 1, 0) = grad p p) : |p.1| ≤ 12 * ε ^ 3 := by
  have heq : σ * p.1 = grad p p - p.2.1 ^ 3 := by
    rw [grad_apply] at hstat
    linarith only [hstat]
  have hcube : |p.2.1 ^ 3| ≤ 10 * ε ^ 3 := by
    rw [abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (small_second hcost hε) 3
    linarith only [hh, pow_pos hε 3]
  calc
    |p.1| = |σ * p.1| := by rw [abs_mul, hσ, one_mul]
    _ ≤ |grad p p| + |p.2.1 ^ 3| := by rw [heq]; exact abs_sub _ _
    _ ≤ 12 * ε ^ 3 := by
      rw [abs_of_nonneg (self_nonneg p)]
      linarith only [small_self hcost, hcube, mul_le_mul_of_nonneg_right he (pow_pos hε 3).le]

private lemma small_fraction {X X' σ a : ℝ} (hσ : |σ| = 1) (hopp : σ * X ≤ 0)
    (ha : 0 ≤ a) (hstep : X' = (1 - a) * X + a * σ)
    (hX : |X| ≤ 12 * ε ^ 3) (hX' : |X'| ≤ 12 * ε ^ 3) : a ≤ 24 * ε ^ 3 := by
  have hnorm : 1 ≤ |σ - X| := by
    have hs : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    apply (sq_le_sq₀ zero_le_one (abs_nonneg _)).mp
    rw [sq_abs]
    linarith only [hs, hopp, sq_nonneg X]
  calc
    a ≤ a * |σ - X| := le_mul_of_one_le_right ha hnorm
    _ = |X' - X| := by rw [show X' - X = a * (σ - X) by linarith, abs_mul, abs_of_nonneg ha]
    _ ≤ |X'| + |X| := abs_sub _ _
    _ ≤ 24 * ε ^ 3 := by linarith

/-- Any step before the strip boundary is internal and can advance by at most
`30 * ε ^ 3` in the second coordinate. -/
lemma increment (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) {i : ℕ} (hy : (x i).2.1 < 0)
    (hx : |(x i).1| ≤ 12 * ε ^ 3) :
    0 < t i ∧ t i < 1 ∧ t i ≤ 24 * ε ^ 3 ∧
    |(x (i + 1)).1| ≤ 12 * ε ^ 3 ∧ (x (i + 1)).2.1 ≤ (x i).2.1 + 30 * ε ^ 3 := by
  obtain ⟨hneg, σ, hv, hσ, hopp⟩ := oracle_pair R hy (third_nonneg R hstart hε i)
  obtain ⟨ht, hstat⟩ := line_stationary R hneg
  rw [hv] at hstat
  have hx' := small_first hσ (small_cost R hstart hε he (i + 1)) hε he hstat
  have hstep := R.step i
  rw [hv] at hstep
  have htx := congrArg Prod.fst hstep
  have ht' := small_fraction hσ hopp ht.le htx hx hx'
  have he₃ : ε ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hε.le he 3
  refine ⟨ht, by linarith only [ht', he₃], ht', hx', ?_⟩
  have hbound := small_second (small_cost R hstart hε he i) hε
  have hy' : -(1 / 4 : ℝ) ≤ (x i).2.1 := by linarith only [he, (abs_le.mp hbound).1]
  rw [hstep]
  change (1 - t i) * (x i).2.1 + t i * 1 ≤ _
  linarith only [ht', mul_le_mul_of_nonneg_left hy' ht.le]

lemma slow_prefix (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) {i : ℕ} (hi : (i : ℝ) * (60 * ε ^ 2) ≤ 1) :
    (x i).2.1 ≤ -ε + (i : ℝ) * (30 * ε ^ 3) ∧ |(x i).1| ≤ 12 * ε ^ 3 := by
  induction i with
  | zero =>
    rw [hstart, Nat.cast_zero, zero_mul, add_zero]
    refine ⟨le_rfl, ?_⟩
    change |ε ^ 3| ≤ 12 * ε ^ 3
    rw [abs_of_pos (pow_pos hε 3)]
    linarith only [pow_pos hε 3]
  | succ i ih =>
    rw [Nat.cast_succ] at hi ⊢
    have hi' : (i : ℝ) * (60 * ε ^ 2) ≤ 1 := by
      linarith only [hi, sq_nonneg ε]
    obtain ⟨hy, hx⟩ := ih hi'
    have hneg : (x i).2.1 < 0 := by
      linarith only [hy, mul_le_mul_of_nonneg_right hi' hε.le, hε]
    obtain ⟨_, _, _, hx', hy'⟩ := increment R hstart hε he hneg hx
    exact ⟨by linarith only [hy, hy'], hx'⟩

/-- Before the stated horizon the second coordinate is separated from zero and
the absolute error is at least `ε ^ 4 / 64`. -/
theorem slow_error (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) {i : ℕ} (hi : (i : ℝ) ≤ 1 / (60 * ε ^ 2)) :
    (x i).2.1 ≤ -ε / 2 ∧ ε ^ 4 / 64 ≤ cost (x i) - cost 0 := by
  have hi' := (le_div_iff₀ (by positivity : 0 < 60 * ε ^ 2)).mp hi
  have hy := (slow_prefix R hstart hε he hi').1
  have hbound : (x i).2.1 ≤ -ε / 2 := by
    linarith only [hy, mul_le_mul_of_nonneg_right hi' hε.le]
  refine ⟨hbound, ?_⟩
  have hlow : ε / 2 ≤ -(x i).2.1 := by linarith only [hbound]
  have h₄ := pow_le_pow_left₀ (by positivity) hlow 4
  have hz : 0 ≤ (x i).2.2 ^ 4 := by positivity
  rw [cost_zero, cost]
  linarith only [h₄, hz, sq_nonneg (x i).1]

/-- A lower bound on every hitting time, for every tie resolution. -/
theorem hit_lower (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) {T : ℕ} (hT : x T = 0) :
    1 / (60 * ε ^ 2) < (T : ℝ) := by
  by_contra! ht
  have hy := (slow_error R hstart hε he ht).1
  rw [hT] at hy
  change 0 ≤ -ε / 2 at hy
  linarith

theorem slow_hit (R : Run atoms cost grad x v t) (hstart : x 0 = start ε)
    (hε : 0 < ε) (he : ε ≤ 1 / 10) :
    ∃ T, FirstHit x 0 T ∧ 1 / (60 * ε ^ 2) < (T : ℝ) := by
  obtain ⟨T, hT⟩ := finite R
  exact ⟨T, hT, hit_lower R hstart hε he hT.1⟩

/-- The fixed example violates every uniform logarithmic estimate of the proposed form. -/
theorem no_uniform_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧
      ∃ (x v : ℕ → Point) (t : ℕ → ℝ) (T : ℕ), Run atoms cost grad x v t ∧
        x 0 = start ε ∧ FirstHit x 0 T ∧ a + b * Real.log (2 / ‖x 0‖) < (T : ℝ) := by
  let ε := min (1 / 10) (1 / (60 * (a + b + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have he : ε ≤ 1 / 10 := min_le_left _ _
  have hsmall := (le_div_iff₀ (by positivity : 0 < 60 * (a + b + 1))).mp
    (show ε ≤ 1 / (60 * (a + b + 1)) from min_le_right _ _)
  obtain ⟨x, v, t, R, hstart⟩ := exists_run _ (start_mem hε he)
  obtain ⟨T, hT, hlow⟩ := slow_hit R hstart hε he
  refine ⟨ε, hε, he, x, v, t, T, R, hstart, hT, ?_⟩
  rw [hstart, norm_start hε he, show 2 / (2 * ε) = 1 / ε by field_simp]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ε)
  calc
    _ ≤ a + b * (1 / ε) := by
      linarith only [mul_le_mul_of_nonneg_left hlog hb, hb]
    _ ≤ (a + b) / ε := by
      rw [mul_one_div, add_div]
      exact add_le_add_left ((le_div_iff₀ hε).mpr
        (mul_le_of_le_one_right ha (by linarith))) _
    _ ≤ 1 / (60 * ε ^ 2) := by
      rw [div_le_div_iff₀ hε (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hsmall hε.le, sq_nonneg ε]
    _ < _ := hlow

/-- Choosing `ε = 1 / (10 * √i)` gives a polynomial lower bound on the worst absolute
error after an arbitrary positive number of iterations. -/
theorem polynomial_error (i : ℕ) (hi : 1 ≤ i) :
    ∃ (x v : ℕ → Point) (t : ℕ → ℝ), Run atoms cost grad x v t ∧
      1 / (640000 * (i : ℝ) ^ 2) ≤ cost (x i) - cost 0 := by
  have hn : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have hr := Real.one_le_sqrt.mpr hn
  have hn' : 0 < (i : ℝ) := zero_lt_one.trans_le hn
  have hr' := zero_lt_one.trans_le hr
  let ε := 1 / (10 * √(i : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 / 10 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have he₂ : ε ^ 2 = 1 / (100 * (i : ℝ)) := by
    rw [show ε = 1 / (10 * √(i : ℝ)) from rfl, div_pow, one_pow, mul_pow, Real.sq_sqrt hn'.le]
    norm_num
  have htime : (i : ℝ) ≤ 1 / (60 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity), he₂]
    field_simp
    norm_num
  have hlower : ε ^ 4 / 64 = 1 / (640000 * (i : ℝ) ^ 2) := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, he₂]
    field_simp
    ring
  obtain ⟨x, v, t, R, hstart⟩ := exists_run _ (start_mem hε he)
  exact ⟨x, v, t, R, hlower ▸ (slow_error R hstart hε he htime).2⟩

/-- Even the absolute geometric bound fails for this single objective and tetrahedron. -/
theorem no_absolute_geometric {C q : ℝ} (hC : 0 < C) (hq : 0 < q) (hql : q < 1) :
    ∃ (x v : ℕ → Point) (t : ℕ → ℝ) (i : ℕ), Run atoms cost grad x v t ∧
      C * q ^ i < cost (x i) - cost 0 := by
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq.le hql
  have hev := hlim.eventually (gt_mem_nhds (by positivity : 0 < 1 / (640000 * C)))
  obtain ⟨i, hi, hsmall⟩ := ((Filter.eventually_ge_atTop 1).and hev).exists
  obtain ⟨x, v, t, R, hlow⟩ := polynomial_error i hi
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hs : (i : ℝ) ^ 2 * q ^ i < 1 / (640000 * C) := hsmall
  refine ⟨x, v, t, i, R, lt_of_lt_of_le ?_ hlow⟩
  rw [lt_div_iff₀ (by positivity)] at hs ⊢
  linarith only [hs]

/-- Strict convexity here admits no positive lower curvature parameter. -/
theorem no_positive_curvature {μ L : ℝ} (hμ : 0 < μ) :
    ¬ Problem atoms cost grad 0 μ L 2 := by
  intro P
  have hg : ∀ z, |grad 0 z| ≤ 0 * ‖z‖ := by intro z; norm_num [grad_apply]
  obtain ⟨C, q, hC, hq, hql, hgeo⟩ := absolute_geometric P exposes hμ le_rfl hg
  obtain ⟨x, v, t, i, R, hbad⟩ := no_absolute_geometric hC hq hql
  exact hbad.not_ge (hgeo x v t R i)

def gradient (p : Point) : Point := (p.1, p.2.1 ^ 3, p.2.2 ^ 3)

def dot (p q : Point) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

lemma grad_dot (p z : Point) : grad p z = dot (gradient p) z := rfl

private lemma cube_lipschitz_sq {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (u ^ 3 - v ^ 3) ^ 2 ≤ 3 ^ 2 * (u - v) ^ 2 := by
  have hl : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
    linarith only [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
  have hh : u ^ 2 + u * v + v ^ 2 ≤ 3 := by
    linarith only [unit_sq hu, unit_sq hv, sq_nonneg (u - v)]
  rw [show u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hh 2) (sq_nonneg _)

/-- In Euclidean coordinates the gradient is 3-Lipschitz, in squared form. -/
theorem gradient_lipschitz {p q : Point} (hp : p ∈ convexHull ℝ atoms)
    (hq : q ∈ convexHull ℝ atoms) :
    dot (gradient p - gradient q) (gradient p - gradient q) ≤
      3 ^ 2 * dot (p - q) (p - q) := by
  have hy := cube_lipschitz_sq ((coord_le p).2.1.trans (norm_le hp))
    ((coord_le q).2.1.trans (norm_le hq))
  have hz := cube_lipschitz_sq ((coord_le p).2.2.trans (norm_le hp))
    ((coord_le q).2.2.trans (norm_le hq))
  simp only [dot, gradient, Prod.fst_sub, Prod.snd_sub]
  linarith only [hy, hz, sq_nonneg (p.1 - q.1)]

/-- The linear oracle uses the actual Fréchet derivative of `cost` on the whole space. -/
theorem hasFDerivAt_cost (p : Point) :
    HasFDerivAt cost (⟨grad p, continuous_grad_apply p⟩ : Point →L[ℝ] ℝ) p := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  have hx := hid.fst.mul hid.fst
  have hy := hid.snd.fst.mul hid.snd.fst
  have hz := hid.snd.snd.mul hid.snd.snd
  have hs := (hx.mul_const (1 / 2)).add (((hy.mul hy).add (hz.mul hz)).mul_const (1 / 4))
  convert! hs using 1
  · funext z
    simp [cost]
    ring
  · apply ContinuousLinearMap.ext
    intro z
    simp [grad_apply]
    ring

theorem fderiv_cost (p : Point) : (fderiv ℝ cost p).toLinearMap = grad p := by
  rw [(hasFDerivAt_cost p).fderiv]

/-- Strong convexity already fails on midpoints with one endpoint at the origin. -/
theorem not_strongConvexOn {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn (convexHull ℝ atoms) μ cost := by
  intro h
  let ε := min (μ / 10) (1 / 10)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have he : ε ≤ 1 / 10 := min_le_right _ _
  have hu : ε ≤ μ / 10 := min_le_left _ _
  have hsq : 5 * ε ^ 2 < μ := by nlinarith
  have hmid := h.2 (start_mem hε he) problem.feasible (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [sub_zero, norm_start hε he, cost_zero, smul_eq_mul, smul_eq_mul] at hmid
  have hpos := cost_nonneg ((1 / 2 : ℝ) • start ε + (1 / 2 : ℝ) • (0 : Point))
  linarith only [hmid, hpos, cost_start hε he, mul_lt_mul_of_pos_right hsq (pow_pos hε 2)]


private lemma extreme_of_price {p : Point} (hp : p ∈ atoms) (ℓ : Point →ₗ[ℝ] ℝ)
    (hℓ : ∀ z ∈ atoms, ‖z - p‖ ≤ 2 * ℓ (z - p)) :
    p ∈ (convexHull ℝ atoms).extremePoints ℝ := by
  have hbound : convexHull ℝ atoms ⊆ {z | ‖z - p‖ ≤ 2 * ℓ (z - p)} := by
    apply convexHull_min (fun z hz ↦ hℓ z hz)
    intro u hu v hv a b ha hb hab
    change ‖u - p‖ ≤ 2 * ℓ (u - p) at hu
    change ‖v - p‖ ≤ 2 * ℓ (v - p) at hv
    change ‖a • u + b • v - p‖ ≤ 2 * ℓ (a • u + b • v - p)
    have heq : a • u + b • v - p = a • (u - p) + b • (v - p) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ atoms hp, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, heq⟩
  by_contra hne
  have h₁ : ‖u - p‖ ≤ 2 * ℓ (u - p) := hbound hu
  have h₂ : ‖v - p‖ ≤ 2 * ℓ (v - p) := hbound hv
  have h₃ := congrArg ℓ heq
  rw [map_sub] at h₁ h₂
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₃
  have h₄ : ℓ p < ℓ u := by linarith only [h₁, norm_sub_pos_iff.mpr hne]
  have h₅ : ℓ p ≤ ℓ v := by linarith only [h₂, norm_nonneg (v - p)]
  linarith only [h₃, mul_lt_mul_of_pos_left h₄ ha, mul_le_mul_of_nonneg_left h₅ hb.le,
    congrArg (fun r ↦ r * ℓ p) hab]

/-- All four supplied atoms are genuine vertices and there are no others. -/
theorem vertices : (convexHull ℝ atoms).extremePoints ℝ = atoms := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro p hp
  rcases atom_cases hp with rfl | rfl | rfl | rfl
  · apply extreme_of_price hp expose
    intro z hz
    rcases atom_cases hz with rfl | rfl | rfl | rfl <;>
      norm_num [plus, minus, top, expose, Prod.norm_def]
  · apply extreme_of_price hp (grad (-1, 0, 0))
    intro z hz
    rcases atom_cases hz with rfl | rfl | rfl | rfl <;>
      norm_num [plus, minus, top, grad_apply, Prod.norm_def, Prod.sub_def]
  · apply extreme_of_price hp (grad (1, 0, 0))
    intro z hz
    rcases atom_cases hz with rfl | rfl | rfl | rfl <;>
      norm_num [plus, minus, top, grad_apply, Prod.norm_def, Prod.sub_def]
  · apply extreme_of_price hp (grad (0, 0, -1))
    intro z hz
    rcases atom_cases hz with rfl | rfl | rfl | rfl <;>
      norm_num [plus, minus, top, grad_apply, Prod.norm_def, Prod.sub_def]

/-- Exact runs on the actual extreme points with the actual derivative exist,
and every such run from the given start has a finite but long first hitting time. -/
theorem slow_family (hε : 0 < ε) (he : ε ≤ 1 / 10) :
    let A := (convexHull ℝ atoms).extremePoints ℝ
    let g := fun p ↦ (fderiv ℝ cost p).toLinearMap
    (∃ (x v : ℕ → Point) (t : ℕ → ℝ), Run A cost g x v t ∧ x 0 = start ε) ∧
      ∀ (x v : ℕ → Point) (t : ℕ → ℝ), Run A cost g x v t → x 0 = start ε →
        ∃ T, FirstHit x 0 T ∧ 1 / (60 * ε ^ 2) < (T : ℝ) := by
  have hg : (fun p ↦ (fderiv ℝ cost p).toLinearMap) = grad := funext fderiv_cost
  rw [vertices, hg]
  exact ⟨exists_run _ (start_mem hε he), fun _ _ _ R hs ↦ slow_hit R hs hε he⟩

end FW.Quartic
