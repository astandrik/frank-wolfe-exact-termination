import ExactTermination

/-! External contract tests. In particular the uniform bound in the second statement
depends only on the problem, while it is impossible in the third one. -/

set_option autoImplicit false

section
open FW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (A : Set E) (f : E → ℝ) (g : E → E →L[ℝ] ℝ) (c : E) (μ L : ℝ)
    (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (sc : StrongConvexOn (convexHull ℝ A) μ f) (hμ : 0 < μ) (hm : μ ≤ L) :
    ∃ D H C q : ℝ, 0 < D ∧ 0 < H ∧ 1 ≤ D * H ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧
      (∀ a ∈ convexHull ℝ A, ∃ x v t,
        Run A f (fun z ↦ (g z).toLinearMap) x v t ∧ x 0 = a) ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f (fun z ↦ (g z).toLinearMap) x v t →
        (∃ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) ∧
          (x 0 ≠ c → (T : ℝ) ≤ timeBound μ L D H ‖x 0 - c‖)) ∧
        ∀ i, f (x i) - f c ≤ C * q ^ i :=
  polytope_logarithmic fin hc opt df lip sc hμ hm

end

section
open FW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (A : Set E) (fin : A.Finite) (c : E) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn (fun x : E ↦ ‖x‖ ^ 2) (convexHull ℝ A) c)
    (hn : c ∉ (convexHull ℝ A).extremePoints ℝ) :
    ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ),
      Run ((convexHull ℝ A).extremePoints ℝ) (fun z ↦ ‖z‖ ^ 2)
        (fun z ↦ (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) z).toLinearMap) x v t →
      ∀ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) → T ≤ N := by
  rcases (Quadratic.polytope_dichotomy fin hc opt).2 with h|h
  · exact (hn h.1).elim
  · exact h.2

end

section
open FrankWolfe.Tetra

example :
    (∀ p ∈ convexHull ℝ atoms, ∃ x, Exact x ∧ x 0 = p) ∧
    (∀ x, Exact x → ∃ T : ℕ, x T = 0 ∧ ∀ i < T, x i ≠ 0) ∧
    ¬ ∃ N : ℕ, ∀ x, Exact x → ∃ i ≤ N, x i = 0 :=
  pointwise_not_uniform

example (e : ℝ) (he : 0 < e) (hb : e ≤ 1 / 16)
    (x : ℕ → Point) (hr : Exact x) (hs : x 0 = (-2 * e, e, 3 * e)) :
    ∃ T : ℕ, (x T = 0 ∧ ∀ i < T, x i ≠ 0) ∧
      |(T : ℝ) - Real.log (1 / e) / Real.log (5 / 3)| ≤ 5 ∧
      8 / 35 ≤ q (x (T - 1)) / q (x 0) ∧
      |q (x (T - 1)) / q (x 0) - 9 / 14| ≤ 4 * e :=
  precise_time he hb hr hs

example (N : ℕ) :
    ∃ p ∈ interior (convexHull ℝ atoms), (∃ x, Exact x ∧ x 0 = p) ∧
      ∃ T : ℕ, N < T ∧ ∀ x, Exact x → x 0 = p → x T = 0 ∧ ∀ i < T, x i ≠ 0 :=
  exact_unbounded N

end

section
open PlanarFW

example (q : Quadratic) (A : Finset Point) (p : Point)
    (pos : ∀ x : Point, x ≠ 0 → 0 < q.form x x)
    (he : p ∈ (polygon A).extremePoints ℝ) (hm : ∀ z ∈ polygon A, q.value p ≤ q.value z) :
    ∃ N : ℕ, ∀ X U : ℕ → Point, X 0 ∈ polygon A → q.Run A X U → ∀ n ≥ N, X n = p :=
  Quadratic.uniform_hitting pos he hm

end

section
open FW.Quartic

example (e : ℝ) (he : 0 < e) (hb : e ≤ 1 / 10) :
    let A := (convexHull ℝ atoms).extremePoints ℝ
    let g := fun p ↦ (fderiv ℝ cost p).toLinearMap
    (∃ x v t, FW.Run A cost g x v t ∧ x 0 = (e ^ 3, -e, 2 * e)) ∧
      ∀ x v t, FW.Run A cost g x v t → x 0 = (e ^ 3, -e, 2 * e) →
        ∃ T : ℕ, (x T = 0 ∧ ∀ i < T, x i ≠ 0) ∧ 1 / (60 * e ^ 2) < (T : ℝ) :=
  slow_family he hb

end

section
open FW FW.Quadratic Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Set E} {c : E}

example (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (h : c ∉ A)
    (opt : IsMinOn (fun z : E ↦ ‖z‖^2) (convexHull ℝ A) c) :
    let D := Metric.diam (convexHull ℝ A)
    let F := {a ∈ A | ⟪c, a⟫ = ‖c‖^2}
    let B := {p ∈ F ×ˢ F | ⟪p.1, p.2⟫ < ‖c‖^2}
    ∃ η δ ν r : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ν ∧
      IsLeast ((fun p : E × E ↦ (‖c‖^2 - ⟪p.1, p.2⟫)^2 / ‖c - p.2‖^2) '' B) η ∧
      IsLeast ((fun p : E × E ↦ ‖c‖^2 - ⟪p.1, p.2⟫) '' B) δ ∧
      IsLeast ((fun z : E ↦ ‖z‖^2 - ‖c‖^2) '' A) ν ∧
      IsGreatest ((fun z : E ↦ ‖z‖^2) '' A) r ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        ∀ T : ℕ, (x T = c ∧ ∀ i < T, x i ≠ c) → 2 ≤ T →
          (T : ℝ) + 2 ≤ 4 * D^2 / η ∧
          ((T - (⌊4 * D^2 / ν⌋₊ - 3) : ℕ) : ℝ) * δ ≤ r - ‖c‖^2 :=
  two_horizons fin hc h opt

example (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (h : c ∉ A)
    (opt : IsMinOn (fun z : E ↦ ‖z‖^2) (convexHull ℝ A) c)
    (r : ℝ) (rad : ∀ z ∈ A, ‖z‖^2 = r) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast (deficit c '' tightPairs A c) δ ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        ∀ T : ℕ, FirstHit x c T → (T : ℝ) * δ ≤ r - ‖c‖^2 :=
  tight_linear fin hc h opt rad

example (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ) :
    ∃ h : E →L[ℝ] ℝ, ∀ w ∈ A, w ≠ c → 1 ≤ h (w - c) :=
  exists_exposing_normal fin hc

end

section
open FW
open FW.Quadratic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Set E} {c : E}

example (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn (fun z : E ↦ ‖z‖^2) (convexHull ℝ A) c) :
    (∀ (x v : ℕ → E) (t : ℕ → ℝ), Run ((convexHull ℝ A).extremePoints ℝ)
      objective derivative x v t → ∃ i : ℕ, x i = c) ↔
      c ∈ (convexHull ℝ A).extremePoints ℝ ∨
      ∀ p ∈ convexHull ℝ A, p ≠ c → ∀ q ∈ convexHull ℝ A, ∃ r : ℝ, q-c = r • (p-c) :=
  pointwise_iff fin hc opt

example (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn (fun z : E ↦ ‖z‖^2) (convexHull ℝ A) c)
    (out : c ∉ A) (notLine : ¬ OnOneLine (convexHull ℝ A) c)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ z ∈ convexHull ℝ A, z ≠ c ∧ ‖z-c‖ < ε ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        x 0 = z → ∀ i, x i ≠ c :=
  near_failure fin hc opt out notLine pos

end

section
open FW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set E} {f : E → ℝ} {g : E → E →ₗ[ℝ] ℝ} {c : E}
  {h : E →ₗ[ℝ] ℝ} {μ L D H : ℝ}

example (P : Problem A f g c μ L D) (S : Exposes A c h D H) (hm : 0 < μ) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ),
      Run A f g x v t → ∀ i ≥ N, f (x i) - f c ≤ ε * (f (x 0) - f c)) ↔
      ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t → x N = c :=
  uniform_relative_iff P S hm

example (P : Problem A f g c μ L D) (S : Exposes A c h D H) (hm : 0 < μ)
    (no : ¬ ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t → x N = c)
    (n : ℕ) (q : ℝ) (pos : 0 ≤ q) (lt : q < 1) :
    ∃ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t ∧
      0 < f (x 0) - f c ∧ q * (f (x 0) - f c) < f (x n) - f c ∧
      f (x n) - f c ≤ f (x 0) - f c :=
  nearly_unchanged P S hm no n pos lt

end

section
open PlanarFW
example (A : Finset Point) (f : Point → ℝ) (g : Point → Point →L[ℝ] ℝ) (L : ℝ)
    (he : (0:Point) ∈ (polygon A).extremePoints ℝ) (opt : IsMinOn f (polygon A) 0)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (df : ∀ z ∈ polygon A, HasFDerivWithinAt f (g z) (polygon A) z)
    (lip : ∀ z ∈ polygon A, ∀ y ∈ polygon A, ‖g y - g z‖ ≤ L * ‖y-z‖)
    (hL : 0 < L) (cv : ConvexOn ℝ (polygon A) f) :
    ∃ W : ℕ, ∀ (x v : ℕ → Point) (t : ℕ → ℝ),
      FW.Run (A:Set Point) f (fun y ↦ (g y).toLinearMap) x v t → x (W+A.card) = 0 :=
  PlanarFW.Smooth.uniform_hitting he opt uniq df lip hL cv
end

section
open FrankWolfe.Tetra
example (n : ℕ) :
    IsLUB {r : ℝ | ∃ x : ℕ → Point, Exact x ∧ 0 < q (x 0) ∧ r = q (x n) / q (x 0)} 1 :=
  relative_supremum n
end
