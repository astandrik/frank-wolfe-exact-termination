import ExactTime

/-!
# Constants intrinsic to the polytope

We use the actual metric diameter of the hull and the operator norm of any normalized
exposing functional. The bound holds for each admissible choice of that functional.
-/

set_option autoImplicit false

namespace FW

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set E} {c : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ} {μ L : ℝ}

/-- A finite polytope has a continuous normal at each extreme point, strictly separating
that point from the remaining generators with unit margin. -/
theorem exists_exposing_normal (fin : A.Finite)
    (hc : c ∈ (convexHull ℝ A).extremePoints ℝ) :
    ∃ h : E →L[ℝ] ℝ, ∀ w ∈ A, w ≠ c → 1 ≤ h (w - c) := by
  obtain ⟨h,H,S⟩ := exposes_of_extreme fin hc zero_lt_one
  exact ⟨h.mkContinuous H (fun z ↦ by rw [Real.norm_eq_abs]; exact S.bound z), S.separates⟩

/-- Sharp parameter bookkeeping for a given separator. H is the operator norm of h
and D is the diameter itself, including for polytopes with redundant generators. -/
theorem exposed_diameter (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (h : E →L[ℝ] ℝ) (sep : ∀ w ∈ A, w ≠ c → 1 ≤ h (w - c))
    (hd : 0 < Metric.diam (convexHull ℝ A)) :
    Exposes A c h.toLinearMap (Metric.diam (convexHull ℝ A)) ‖h‖ := by
  have hc' : c ∈ A := extremePoints_convexHull_subset hc
  have ne : ∃ v ∈ A, v ≠ c := by
    by_contra! bad
    have eq : A = {c} := Set.ext fun v ↦
      ⟨fun hv ↦ bad v hv, fun h ↦ (Set.mem_singleton_iff.mp h).symm ▸ hc'⟩
    rw [eq, convexHull_singleton, Metric.diam_singleton] at hd
    exact lt_irrefl _ hd
  obtain ⟨z, hz, hn⟩ := ne
  have hb := (fin.isCompact_convexHull ℝ).isBounded
  have d := Metric.dist_le_diam_of_mem hb (subset_convexHull _ _ hz) hc.1
  rw [dist_eq_norm] at d
  have prod : 1 ≤ Metric.diam (convexHull ℝ A) * ‖h‖ := by
    rw [mul_comm]
    apply (sep z hz hn).trans
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact h.le_opNorm_of_le d)
  have hp : 0 < ‖h‖ := pos_of_mul_pos_right (zero_lt_one.trans_le prod) hd.le
  exact ⟨hp, prod, fun x ↦ by rw [← Real.norm_eq_abs]; exact h.le_opNorm x, sep⟩

/-- Exact first hit with the constants from the analytic bound. When the initial point
is not optimal, positivity of the diameter follows from feasibility alone. -/
theorem prescribed_bound (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (sc : StrongConvexOn (convexHull ℝ A) μ f) (hμ : 0 < μ) (hm : μ ≤ L)
    (h : E →L[ℝ] ℝ) (sep : ∀ w ∈ A, w ≠ c → 1 ≤ h (w - c))
    {x v : ℕ → E} {t : ℕ → ℝ} (R : Run A f (fun z ↦ (g z).toLinearMap) x v t)
    (start : x 0 ≠ c) :
    let D := Metric.diam (convexHull ℝ A)
    let K := L / μ * D ^ 2 * ‖h‖ ^ 2
    ∃ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) ∧
      (T : ℝ) ≤ (⌈16 * K⌉₊ : ℝ) + 2 +
        (2 * Real.log K + 4 * Real.log (D / ‖x 0 - c‖)) / (-Real.log (1 - 1 / (4 * K))) := by
  have hB := (fin.isCompact_convexHull ℝ).isBounded
  have hd := Metric.diam_pos ⟨x 0, R.start, c, hc.1, start⟩ hB
  have P := problem_of_smooth hc opt df lip sc hμ.le hm (hμ.trans_le hm) hd
    (fun _ ha _ hb ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hB hb ha)
  exact logarithmic_hit P (exposed_diameter fin hc h sep hd) R hμ start

end FW

section
open FW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (A : Set E) (c : E) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (L : ℝ)
    (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (uniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (hL : 0 < L) (cv : ConvexOn ℝ (convexHull ℝ A) f)
    (x v : ℕ → E) (t : ℕ → ℝ) (R : Run A f (fun z ↦ (g z).toLinearMap) x v t) :
    ∃ T : ℕ, x T = c ∧ ∀ i < T, x i ≠ c :=
  polytope_finite fin hc opt uniq df lip hL cv R

end

section
open FW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (A : Set E) (c : E) (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn (fun z : E ↦ ‖z‖ ^ 2) (convexHull ℝ A) c) :
    let V := (convexHull ℝ A).extremePoints ℝ
    let f := fun z : E ↦ ‖z‖ ^ 2
    let g := fun p : E ↦ (fderiv ℝ f p).toLinearMap
    (∀ z ∈ convexHull ℝ A, ∃ x v t, Run V f g x v t ∧ x 0 = z) ∧
    ((c ∈ V ∧ ∃ D H C r : ℝ, 0 < D ∧ 0 < H ∧ 1 ≤ D * H ∧ 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ x v t, Run V f g x v t →
        (∃ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) ∧
          (x 0 ≠ c → (T : ℝ) ≤ timeBound 2 2 D H ‖x 0 - c‖)) ∧
        ∀ i, f (x i) - f c ≤ C * r ^ i) ∨
    (c ∉ V ∧ ∃ N : ℕ, ∀ x v t, Run V f g x v t →
      ∀ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) → T ≤ N)) :=
  Quadratic.polytope_dichotomy fin hc opt

end

section
open FrankWolfe.Tetra

example :
    (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ x : ℕ → Point, Exact x → ∀ i, q (x i) ≤ C * r ^ i) ∧
    ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ x : ℕ → Point, Exact x → ∀ i, q (x i) ≤ C * r ^ i * q (x 0) :=
  absolute_not_relative

end

section
open FrankWolfe.Tetra

/-- The exact constants on every reciprocal integer start, without a tie policy. -/
theorem reciprocal_bounds (m : ℕ) (hm : 16 ≤ m) :
    let ε := 1 / (m : ℝ)
    ∃ T : ℕ, 0 < ε ∧ ε ≤ 1/16 ∧ start ε ∈ interior (convexHull ℝ atoms) ∧
      (∃ x, Exact x ∧ x 0 = start ε) ∧ TieFree ε T ∧
      2 + Real.log (1 + 4 / (45 * ε)) / Real.log (5 / 3) ≤ (T : ℝ) ∧
      T ≤ 2 + ⌈Real.log (1 + 6 / (5 * ε)) / Real.log (5 / 3)⌉₊ ∧
      ∀ x, Exact x → x 0 = start ε → x T = 0 ∧ ∀ i < T, x i ≠ 0 := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have p : 0 < (1 : ℝ) / m := one_div_pos.mpr (by linarith)
  have h : 1 / (m : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hm'
  obtain ⟨T, _, tf, bnd, all⟩ := reciprocal m hm
  refine ⟨T, p, h, start_mem_interior p h, ⟨_, exact_orbit p h, rfl⟩, tf, bnd.1, bnd.2, ?_⟩
  intro x hx eq
  have steps := ((full_run x).mpr ((exact_iff x).mp hx)).2
  exact (all x ⟨eq, fun i _ _ ↦ steps i⟩).2.1

end
