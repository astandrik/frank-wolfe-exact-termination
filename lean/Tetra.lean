import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed tetrahedron with unbounded finite Frank–Wolfe hitting times

The objective `q` is the sum of the three squared real coordinates. The score `dot x y` is
half the linear objective at `x` applied to `y`. Theorem `step_iff` checks the vertex against
the whole convex hull and the output against every point of the chosen segment.

* `tetrahedron` gives explicit upper and lower bounds when ties favor the origin.
* `FirstHit.arbitrary_runs` bounds the extra delay for all other tie rules by one.
* `reciprocal` proves that no tie occurs from reciprocal integer starts with denominator ≥ 16.
* `unbounded` gives a dyadic start for every prescribed lower bound on the hitting time.
* `no_uniform_relative_rate` rules out a uniform relative geometric objective bound.
-/

noncomputable section
namespace FrankWolfe.Tetra

abbrev Point := ℝ × ℝ × ℝ

def u : Point := (1, 2, 0)
def v : Point := (1, -2, 0)
def w : Point := (-1, 0, 1)
def Vertex (x : Point) : Prop := x = 0 ∨ x = u ∨ x = v ∨ x = w

/-- The fourth weight, at the origin, is `1 - (a + b + c)`. -/
def combo (a b c : ℝ) : Point := (a + b - c, 2 * a - 2 * b, c)

def Feasible (x : Point) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ x = combo a b c

theorem combo_eq (a b c : ℝ) : combo a b c = a • u + b • v + c • w := by
  ext <;> simp [combo, u, v, w] <;> ring

theorem combo_injective {a b c d f g : ℝ} (h : combo a b c = combo d f g) :
    a = d ∧ b = f ∧ c = g := by
  simp only [combo, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by linarith, by linarith, h₃⟩

def dot (x y : Point) : ℝ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2
def q (x : Point) : ℝ := dot x x
def blend (x y : Point) (t : ℝ) : Point :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2.1 + t * y.2.1, (1 - t) * x.2.2 + t * y.2.2)

theorem blend_eq (x y : Point) (t : ℝ) : blend x y t = (1 - t) • x + t • y := rfl

theorem q_nonneg (x : Point) : 0 ≤ q x := by
  unfold q dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem q_zero_iff (x : Point) : q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold q dot at h
    ext <;> change _ = (0 : ℝ) <;> nlinarith
  · rintro rfl
    norm_num [q, dot]

theorem feasible_blend {x y : Point} (hx : Feasible x) (hy : Feasible y)
    {t : ℝ} (ht : 0 ≤ t) (h₁ : t ≤ 1) : Feasible (blend x y t) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hx
  obtain ⟨d, f, g, hd, hf, hg, hr, rfl⟩ := hy
  have ht' := sub_nonneg.mpr h₁
  refine ⟨(1 - t) * a + t * d, (1 - t) * b + t * f, (1 - t) * c + t * g, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · linarith only [mul_le_mul_of_nonneg_left hs ht', mul_le_mul_of_nonneg_left hr ht]
  · ext <;> simp only [blend, combo] <;> ring

theorem vertex_feasible {x : Point} (h : Vertex x) : Feasible x := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, by norm_num [combo, Prod.ext_iff]⟩
  · exact ⟨1, 0, 0, by norm_num [combo, u]⟩
  · exact ⟨0, 1, 0, by norm_num [combo, v]⟩
  · exact ⟨0, 0, 1, by norm_num [combo, w]⟩

def start (e : ℝ) : Point := (-2 * e, e, 3 * e)

theorem start_weights (e : ℝ) : start e = combo (3 * e / 4) (e / 4) (3 * e) := by
  ext <;> simp only [start, combo] <;> ring

theorem start_feasible {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) : Feasible (start e) :=
  ⟨3 * e / 4, e / 4, 3 * e, by positivity, by positivity, by positivity, by linarith,
    start_weights e⟩

theorem q_start (e : ℝ) : q (start e) = 14 * e ^ 2 := by
  simp only [q, dot, start]
  ring

/-- The test for a genuine Frank–Wolfe vertex oracle with priority for the origin. -/
def Oracle (x y : Point) : Prop :=
  Vertex y ∧ (∀ z, Vertex z → dot x y ≤ dot x z) ∧ (dot x y = 0 → y = 0)

def StrictOracle (x y : Point) : Prop :=
  Vertex y ∧ ∀ z, Vertex z → z ≠ y → dot x y < dot x z

def LineMin (x y z : Point) : Prop :=
  (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = blend x y t) ∧
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → q z ≤ q (blend x y s)

/-- A selector for the explicit sequence, verified along the entire orbit in `orbit_valid`. -/
def pick (x : Point) : Point :=
  if dot x u < 0 then u else if dot x v < 0 then v else 0

def fraction (Q a : ℝ) : ℝ := (Q + a) / (5 + Q + 2 * a)

def move (x : Point) : Point :=
  if pick x = 0 then 0 else blend x (pick x) (fraction (q x) (-dot x (pick x)))

def orbit (e : ℝ) : ℕ → Point
  | 0 => start e
  | n + 1 => move (orbit e n)

def FirstHit (e : ℝ) (T : ℕ) : Prop :=
  orbit e T = 0 ∧ ∀ i < T, orbit e i ≠ 0 ∧ Feasible (orbit e i) ∧
    Oracle (orbit e i) (pick (orbit e i)) ∧ LineMin (orbit e i) (pick (orbit e i)) (orbit e (i + 1))

def TieFree (e : ℝ) (T : ℕ) : Prop := ∀ i < T, StrictOracle (orbit e i) (pick (orbit e i))

/-- No tie priority is required in an arbitrary step. -/
def Step (x z : Point) : Prop :=
  ∃ y, Vertex y ∧ (∀ r, Vertex r → dot x y ≤ dot x r) ∧ LineMin x y z

/-- A run may stop being specified as soon as it reaches zero. No rule is imposed past `T`. -/
def RunTo (e : ℝ) (xs : ℕ → Point) (T : ℕ) : Prop :=
  xs 0 = start e ∧ ∀ i < T, (∀ j ≤ i, xs j ≠ 0) → Step (xs i) (xs (i + 1))

def Hits (xs : ℕ → Point) (T : ℕ) : Prop := xs T = 0 ∧ ∀ i < T, xs i ≠ 0

private theorem dot_zero (x : Point) : dot x 0 = 0 := by simp [dot]

/-! ## Geometry of the tetrahedron and equivalence with the segment formulation -/

theorem convex_feasible : Convex ℝ {x | Feasible x} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  have h := feasible_blend hx hy hb (show b ≤ 1 by linarith)
  rw [blend_eq, show 1 - b = a by linarith] at h
  exact h

/-- The explicit four weights describe exactly the Mathlib convex hull. -/
theorem feasible_iff (x : Point) : Feasible x ↔ x ∈ convexHull ℝ {y | Vertex y} := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    refine mem_convexHull_of_exists_fintype ![a, b, c, 1 - (a + b + c)] ![u, v, w, 0]
      ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact sub_nonneg.mpr hs
    · rw [Fin.sum_univ_four]
      change a + b + c + (1 - (a + b + c)) = 1
      ring
    · intro i
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
    · rw [Fin.sum_univ_four, combo_eq]
      change a • u + b • v + c • w + (1 - (a + b + c)) • (0 : Point) = _
      rw [smul_zero, add_zero]
  · intro hx
    exact convexHull_min (fun _ hv ↦ vertex_feasible hv) convex_feasible hx

theorem score_min_on_hull {x y : Point} (h : ∀ z, Vertex z → dot x y ≤ dot x z)
    {r : Point} (hr : Feasible r) : dot x y ≤ dot x r := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hr
  have h₀ := h 0 (Or.inl rfl)
  rw [dot_zero] at h₀
  have hu := h u (Or.inr (Or.inl rfl))
  have hv := h v (Or.inr (Or.inr (Or.inl rfl)))
  have hw := h w (Or.inr (Or.inr (Or.inr rfl)))
  have hd : dot x (combo a b c) = a * dot x u + b * dot x v + c * dot x w := by
    simp only [dot, combo, u, v, w]
    ring
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
    mul_le_mul_of_nonneg_left hw hc, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) h₀]

theorem lineMin_iff (x y z : Point) :
    LineMin x y z ↔ z ∈ segment ℝ x y ∧ ∀ r ∈ segment ℝ x y, q z ≤ q r := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨⟨t, ht, ht', he⟩, h⟩
    refine ⟨⟨t, ⟨ht, ht'⟩, he.symm⟩, ?_⟩
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    exact h s hs hs'
  · rintro ⟨⟨t, ⟨ht, ht'⟩, he⟩, h⟩
    refine ⟨⟨t, ht, ht', he.symm⟩, ?_⟩
    intro s hs hs'
    exact h _ ⟨s, ⟨hs, hs'⟩, rfl⟩

/-- The step relation uses exactly a vertex minimizing over the entire tetrahedron and
an objective minimum over the entire closed segment. -/
theorem step_iff (x z : Point) :
    Step x z ↔ ∃ y, Vertex y ∧ (∀ r ∈ convexHull ℝ {v | Vertex v}, dot x y ≤ dot x r) ∧
      z ∈ segment ℝ x y ∧ ∀ r ∈ segment ℝ x y, q z ≤ q r := by
  constructor
  · rintro ⟨y, hv, ho, hl⟩
    exact ⟨y, hv, fun r hr ↦ score_min_on_hull ho ((feasible_iff r).mpr hr),
      (lineMin_iff x y z).mp hl⟩
  · rintro ⟨y, hv, ho, hl⟩
    exact ⟨y, hv, fun r hr ↦ ho r (subset_convexHull _ _ hr), (lineMin_iff x y z).mpr hl⟩

theorem Step.feasible {x z : Point} (h : Step x z) (hx : Feasible x) : Feasible z := by
  obtain ⟨y, hv, _, ⟨t, ht, ht', rfl⟩, _⟩ := h
  exact feasible_blend hx (vertex_feasible hv) ht ht'

theorem unique_minimum : Vertex 0 ∧ Feasible 0 ∧ ∀ x : Point, x ≠ 0 → q 0 < q x := by
  refine ⟨Or.inl rfl, vertex_feasible (Or.inl rfl), ?_⟩
  intro x hx
  rw [(q_zero_iff 0).mpr rfl]
  exact lt_of_le_of_ne (q_nonneg x) (Ne.symm (mt (q_zero_iff x).mp hx))

theorem start_positive_weights {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c < 1 ∧ start e = combo a b c :=
  ⟨3 * e / 4, e / 4, 3 * e, by positivity, by positivity, by positivity, by linarith,
    start_weights e⟩

/-- Four separating linear forms expose precisely the four prescribed points. -/
theorem vertex_exposed {x : Point} (hv : Vertex x) :
    ∃ p : Point, ∀ r, Feasible r → dot p r ≤ dot p x → r = x := by
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨(1, 0, 2), ?_⟩
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ h
    simp [dot, combo] at h
    ext <;> simp [combo] <;> linarith
  · refine ⟨(-2, -1, -2), ?_⟩
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ h
    simp [dot, combo, u] at h
    ext <;> simp [combo, u] <;> linarith
  · refine ⟨(-2, 1, -2), ?_⟩
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ h
    simp [dot, combo, v] at h
    ext <;> simp [combo, v] <;> linarith
  · refine ⟨(0, 0, -1), ?_⟩
    rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ h
    simp [dot, combo, w] at h
    ext <;> simp [combo, w] <;> linarith

theorem vertex_iff_extreme (x : Point) :
    Vertex x ↔ x ∈ (convexHull ℝ {y | Vertex y}).extremePoints ℝ := by
  constructor
  · intro hv
    obtain ⟨p, hp⟩ := vertex_exposed hv
    refine ⟨subset_convexHull _ _ hv, ?_⟩
    intro y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    have hmin : dot p x ≤ dot p z := by
      by_contra! hlt
      exact hlt.ne (congrArg (dot p) (hp z ((feasible_iff z).mpr hz) hlt.le))
    have hdot : a * dot p y + b * dot p z = dot p x := by
      rw [← he]
      simp only [dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    apply hp y ((feasible_iff y).mpr hy)
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [hdot, mul_le_mul_of_nonneg_left hmin hb.le,
      congrArg (fun r : ℝ ↦ r * dot p x) hab]
  · exact fun hx ↦ extremePoints_convexHull_subset (A := {y | Vertex y}) hx

/-- The starts are interior even in the ambient three-dimensional space. -/
theorem start_mem_interior {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    start e ∈ interior (convexHull ℝ {y | Vertex y}) := by
  let A (x : Point) := (2 * (x.1 + x.2.2) + x.2.1) / 4
  let B (x : Point) := (2 * (x.1 + x.2.2) - x.2.1) / 4
  let U : Set Point := {x | 0 < A x} ∩ {x | 0 < B x} ∩ {x | 0 < x.2.2} ∩
    {x | A x + B x + x.2.2 < 1}
  have hopen : IsOpen U := by
    unfold U A B
    exact (((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)
  have hstart : start e ∈ U := by
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, A, B, start]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (hopen.mem_nhds hstart) ?_
  rintro x ⟨⟨⟨ha, hb'⟩, hc⟩, hs⟩
  apply (feasible_iff x).mp
  refine ⟨A x, B x, x.2.2, ha.le, hb'.le, hc.le, hs.le, ?_⟩
  ext <;> simp only [A, B, combo] <;> ring

/-! ## Exact projection on a chosen segment -/

private theorem dot_blend (x y z : Point) (t : ℝ) :
    dot (blend x y t) z = (1 - t) * dot x z + t * dot y z := by
  simp only [dot, blend]
  ring

private theorem q_blend (x y : Point) (t : ℝ) :
    q (blend x y t) = (1 - t) ^ 2 * q x + 2 * t * (1 - t) * dot x y + t ^ 2 * q y := by
  simp only [q, dot, blend]
  ring

private theorem fraction_spec {Q a : ℝ} (hQ : 0 < Q) (ha : 0 ≤ a) :
    0 < fraction Q a ∧ fraction Q a < 1 ∧ fraction Q a * (5 + Q + 2 * a) = Q + a := by
  have hd : 0 < 5 + Q + 2 * a := by positivity
  unfold fraction
  exact ⟨by positivity, (div_lt_one hd).mpr (by linarith), div_mul_cancel₀ _ hd.ne'⟩

private theorem projection {x y : Point} {a : ℝ} (hy : q y = 5) (hxy : dot x y = -a)
    (hq : 0 < q x) (ha : 0 ≤ a) :
    let z := blend x y (fraction (q x) a)
    LineMin x y z ∧ dot z y = q z := by
  let t := fraction (q x) a
  let D := 5 + q x + 2 * a
  obtain ⟨ht, h₁, h⟩ := fraction_spec hq ha
  have hD : 0 < D := by unfold D; positivity
  have he : t * D = q x + a := h
  have formula (s : ℝ) : q (blend x y s) = q x - 2 * s * (q x + a) + s ^ 2 * D := by
    rw [q_blend, hy, hxy]
    unfold D
    ring
  refine ⟨⟨⟨t, ht.le, h₁.le, rfl⟩, ?_⟩, ?_⟩
  · intro s _ _
    change q (blend x y t) ≤ _
    rw [formula, formula, ← he]
    linarith only [mul_nonneg (sq_nonneg (s - t)) hD.le]
  · change dot (blend x y t) y = q (blend x y t)
    rw [dot_blend, formula, hxy, show dot y y = 5 from hy, ← he]
    unfold D at *
    linarith only [congrArg (fun r : ℝ ↦ t * r) he, he]

private theorem line_decrease {x y z : Point} (h : LineMin x y z) : q z ≤ q x := by
  simpa [q_blend] using h.2 0 le_rfl zero_le_one

private theorem line_origin (x : Point) : LineMin x 0 0 := by
  refine ⟨⟨1, zero_le_one, le_rfl, ?_⟩, ?_⟩
  · simp [blend_eq]
  · intro s _ _
    rw [(q_zero_iff 0).2 rfl]
    exact q_nonneg _

private theorem strict_oracle {x y : Point} (h : StrictOracle x y) : Oracle x y := by
  refine ⟨h.1, ?_, ?_⟩
  · intro z hz
    by_cases he : z = y
    · rw [he]
    · exact (h.2 z hz he).le
  · intro hp
    by_contra hne
    have hlt := h.2 0 (Or.inl rfl) (Ne.symm hne)
    rw [dot_zero, hp] at hlt
    exact lt_irrefl _ hlt

/-! ## Alternating vertices and bounds on the squared distance -/

private def Pair (y z : Point) : Prop := (y = u ∧ z = v) ∨ (y = v ∧ z = u)

private theorem Pair.flip {y z : Point} (p : Pair y z) : Pair z y := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem Pair.vertex {y z : Point} (p : Pair y z) : Vertex y := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

private theorem Pair.vertices {y z : Point} (p : Pair y z) {r : Point} (hr : Vertex r) :
    r = 0 ∨ r = y ∨ r = z ∨ r = w := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr
  · exact hr.imp_right or_left_comm.mp

private theorem Pair.scores {y z : Point} (p : Pair y z) :
    q y = 5 ∧ dot y z = -3 ∧ y ≠ 0 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [q, dot, u, v, Prod.ext_iff]

private theorem Pair.sum {y z : Point} (p : Pair y z) (x : Point) :
    dot x y + dot x z = 2 * x.1 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [u, v, dot] <;> ring

private theorem Pair.selector {x y z : Point} (p : Pair y z) (hy : dot x y < 0)
    (hz : 0 ≤ dot x z) : pick x = y := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [pick, hy]
  · simp [pick, hy, not_lt.mpr hz]

private def height (x : Point) : ℝ := x.1 + 2 * x.2.2

private theorem Pair.height_one {y z : Point} (p : Pair y z) : height y = 1 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [height, u, v]

private theorem height_blend (x y : Point) (t : ℝ) :
    height (blend x y t) = (1 - t) * height x + t * height y := by
  simp only [height, blend]
  ring

private structure Support (e : ℝ) (x : Point) : Prop where
  feasible : Feasible x
  lower : 4 * e ≤ height x
  upper : q x ≤ 14 * e ^ 2

private theorem Support.q_lower {e : ℝ} {x : Point} (h : Support e x) (he : 0 < e) :
    16 * e ^ 2 / 5 ≤ q x := by
  have hcs : height x ^ 2 ≤ 5 * q x := by
    unfold height q dot
    linarith only [sq_nonneg (2 * x.1 - x.2.2), sq_nonneg x.2.1]
  linarith only [hcs, pow_le_pow_left₀ (show 0 ≤ 4 * e by positivity) h.lower 2]

private theorem Support.positive {e : ℝ} {x : Point} (h : Support e x) (he : 0 < e) :
    0 < q x := lt_of_lt_of_le (by positivity) (h.q_lower he)

private theorem Support.nonzero {e : ℝ} {x : Point} (h : Support e x) (he : 0 < e) :
    x ≠ 0 := mt (q_zero_iff x).mpr (h.positive he).ne'

private theorem Support.w_pos {e : ℝ} {x y z : Point} (h : Support e x) (he : 0 < e)
    (hb : e ≤ 1 / 16) (p : Pair y z) (hy : dot x y ≤ 14 * e ^ 2)
    (hz : dot x z ≤ 14 * e ^ 2) : 0 < dot x w := by
  have hw : 2 * dot x w = height x - 3 * x.1 := by
    simp only [dot, w, height]
    ring
  linarith only [p.sum x, h.lower, he, hw, hy, hz, mul_le_mul_of_nonneg_left hb he.le]

private theorem Support.advance {e : ℝ} {x y z : Point} {t : ℝ} (h : Support e x)
    (hb : e ≤ 1 / 16) (p : Pair y z) (ht : 0 ≤ t) (h₁ : t ≤ 1)
    (hmin : LineMin x y (blend x y t)) : Support e (blend x y t) := by
  refine ⟨feasible_blend h.feasible (vertex_feasible p.vertex) ht h₁, ?_,
    (line_decrease hmin).trans h.upper⟩
  rw [height_blend, p.height_one]
  linarith only [mul_le_mul_of_nonneg_left h.lower (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left (show 4 * e ≤ 1 by linarith) ht]

private theorem active_step {e a : ℝ} {x y z : Point} (he : 0 < e) (hb : e ≤ 1 / 16)
    (h : Support e x) (p : Pair y z) (hy : dot x y = -a) (ha : 0 < a)
    (hz : 0 ≤ dot x z) (hz' : dot x z ≤ 14 * e ^ 2) :
    StrictOracle x (pick x) ∧ LineMin x (pick x) (move x) ∧ Support e (move x) ∧
    dot (move x) y = q (move x) ∧
    dot (move x) z = (1 - fraction (q x) a) * dot x z - 3 * fraction (q x) a ∧
    dot (move x) z ≤ 14 * e ^ 2 := by
  have hy' : dot x y < 0 := by linarith
  have hw := h.w_pos he hb p (hy'.le.trans (by positivity)) hz'
  obtain ⟨hq, hyz, hne⟩ := p.scores
  have hc := p.selector hy' hz
  have hm : move x = blend x y (fraction (q x) a) := by
    simp only [move, hc, if_neg hne, hy, neg_neg]
  rw [hc, hm]
  obtain ⟨ht, h₁, _⟩ := fraction_spec (h.positive he) ha.le
  obtain ⟨hline, horth⟩ := projection hq hy (h.positive he) ha.le
  refine ⟨⟨p.vertex, ?_⟩, hline, h.advance hb p ht.le h₁.le hline, horth, ?_, ?_⟩
  · intro r hr hr'
    rcases p.vertices hr with rfl | rfl | rfl | rfl
    · rwa [dot_zero]
    · exact (hr' rfl).elim
    · exact hy'.trans_le hz
    · exact hy'.trans hw
  · rw [dot_blend, hyz]
    ring
  · rw [dot_blend, hyz]
    linarith only [mul_nonneg ht.le hz, hz', ht]

/-! ## Price recursion and the first nonpositive price parameter -/

private theorem first_bounds {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    2 * e ≤ 3 * fraction (14 * e ^ 2) (4 * e) ∧
    3 * fraction (14 * e ^ 2) (4 * e) ≤ 3 * e := by
  have hd : 0 < 5 + 14 * e ^ 2 + 2 * (4 * e) := by positivity
  unfold fraction
  rw [← mul_div_assoc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · linarith only [he, sq_nonneg e, mul_le_mul_of_nonneg_right hb (sq_nonneg e)]
  · linarith only [he, mul_le_mul_of_nonneg_left hb he.le,
      show 0 < e ^ 3 by positivity]

private def nextPrice (Q a : ℝ) : ℝ := 3 * fraction Q a - (1 - fraction Q a) * Q

/-- The two-sided error estimate for the alternating price recursion. -/
private theorem price_bounds {e Q a : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16)
    (hq : 16 * e ^ 2 / 5 ≤ Q) (hq' : Q ≤ 14 * e ^ 2) (ha : 0 < a) (ha' : a ≤ 3 * e) :
    e ^ 2 ≤ 3 / 5 * a - nextPrice Q a ∧ 3 / 5 * a - nextPrice Q a ≤ 9 * e ^ 2 := by
  have hQ : 0 ≤ Q := le_trans (by positivity) hq
  let D := 5 + Q + 2 * a
  have hD : 0 < D := by unfold D; positivity
  have hd : D ≤ 6 := by
    unfold D
    linarith only [hq', ha', hb, mul_le_mul_of_nonneg_left hb he.le]
  have heq : (3 / 5 * a - nextPrice Q a) * D = (2 + 8 * a / 5) * Q + 6 * a ^ 2 / 5 := by
    have ht : fraction Q a * D = Q + a :=
      (fraction_spec (lt_of_lt_of_le (by positivity) hq) ha.le).2.2
    unfold nextPrice D at *
    linarith only [ht, congrArg (fun r : ℝ ↦ Q * r) ht]
  constructor
  · apply (mul_le_mul_iff_left₀ hD).mp
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg e), mul_nonneg ha.le hQ,
      hq, sq_nonneg a, sq_nonneg e]
  · apply (mul_le_mul_iff_left₀ hD).mp
    rw [heq]
    have hprod := mul_le_mul_of_nonneg_right (show a ≤ 3 / 16 by linarith) hQ
    have hD' : 5 ≤ D := by unfold D; linarith
    linarith only [mul_le_mul_of_nonneg_left hD' (sq_nonneg e), hprod, hq',
      pow_le_pow_left₀ ha.le ha' 2, sq_nonneg e]

private def lower (e : ℝ) (n : ℕ) : ℝ :=
  (2 * e + 45 / 2 * e ^ 2) * (3 / 5) ^ n - 45 / 2 * e ^ 2

private def upper (e : ℝ) (n : ℕ) : ℝ :=
  (3 * e + 5 / 2 * e ^ 2) * (3 / 5) ^ n - 5 / 2 * e ^ 2

private theorem lower_zero (e : ℝ) : lower e 0 = 2 * e := by simp [lower]

private theorem upper_zero (e : ℝ) : upper e 0 = 3 * e := by simp [upper]

private theorem lower_succ (e : ℝ) (n : ℕ) :
    lower e (n + 1) = 3 / 5 * lower e n - 9 * e ^ 2 := by
  unfold lower
  rw [pow_succ]
  ring

private theorem upper_succ (e : ℝ) (n : ℕ) :
    upper e (n + 1) = 3 / 5 * upper e n - e ^ 2 := by
  unfold upper
  rw [pow_succ]
  ring

/-- At time `n+1`, vertex `z` was just selected, and `y` has price `-a`.
The prefix stores the actual vertex and segment comparisons, including strictness. -/
private structure Stage (e : ℝ) (n : ℕ) (a : ℝ) (y z : Point) : Prop where
  before : ∀ i < n + 1, orbit e i ≠ 0 ∧ Feasible (orbit e i) ∧
    StrictOracle (orbit e i) (pick (orbit e i)) ∧ LineMin (orbit e i) (pick (orbit e i))
      (orbit e (i + 1))
  support : Support e (orbit e (n + 1))
  pair : Pair y z
  price : dot (orbit e (n + 1)) y = -a
  orth : dot (orbit e (n + 1)) z = q (orbit e (n + 1))
  cap : dot (orbit e (n + 1)) y ≤ 14 * e ^ 2
  small : a ≤ 3 * e
  lo : lower e n ≤ a
  hi : a ≤ upper e n
  prior : ∀ j < n, 0 < upper e j

private theorem initial {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    Stage e 0 (3 * fraction (14 * e ^ 2) (4 * e)) u v := by
  have h : Support e (start e) := by
    refine ⟨start_feasible he hb, ?_, (q_start e).le⟩
    simp only [height, start]
    linarith
  have p : Pair v u := Or.inr ⟨rfl, rfl⟩
  have hv : dot (start e) v = -(4 * e) := by simp only [dot, start, v]; ring
  have hu : dot (start e) u = 0 := by simp only [dot, start, u]; ring
  obtain ⟨hstrict, hline, hs, horth, hprice, hcap⟩ :=
    active_step he hb h p hv (by positivity) hu.ge (hu.le.trans (by positivity))
  obtain ⟨hlo, hhi⟩ := first_bounds he hb
  refine ⟨?_, hs, p.flip, ?_, horth, hcap, hhi, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i = 0 := by omega
    subst i
    exact ⟨h.nonzero he, h.feasible, hstrict, hline⟩
  · change dot (move (start e)) u = _
    rw [hprice, hu, q_start]
    ring
  · rwa [lower_zero]
  · rwa [upper_zero]
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim

private theorem Stage.advance {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) (hb : e ≤ 1 / 16) (ha : 0 < a) :
    Stage e (n + 1) (nextPrice (q (orbit e (n + 1))) a) z y := by
  let x := orbit e (n + 1)
  have hq := h.support.upper
  obtain ⟨hstrict, hline, hs, horth, hprice, hcap⟩ :=
    active_step he hb h.support h.pair h.price ha (h.orth.symm ▸ q_nonneg x)
      (h.orth.le.trans hq)
  obtain ⟨h₁, h₂⟩ := price_bounds he hb (h.support.q_lower he) hq ha h.small
  refine ⟨?_, hs, h.pair.flip, ?_, horth, hcap, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · exact h.before i hi'
    · exact ⟨h.support.nonzero he, h.support.feasible, hstrict, hline⟩
  · rw [orbit, hprice, h.orth]
    unfold nextPrice
    ring
  · linarith only [h₁, h.small, ha, sq_nonneg e]
  · rw [lower_succ]
    linarith only [h₂, h.lo]
  · rw [upper_succ]
    linarith only [h₁, h.hi]
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact h.prior j hj'
    · exact ha.trans_le h.hi

private theorem stop_step {e a : ℝ} {x y z : Point} (he : 0 < e) (hb : e ≤ 1 / 16)
    (h : Support e x) (p : Pair y z) (hy : dot x y = -a) (ha : a ≤ 0)
    (hcap : dot x y ≤ 14 * e ^ 2) (hz : dot x z = q x) :
    move x = 0 ∧ Oracle x (pick x) ∧ LineMin x (pick x) (move x) ∧
    (a ≠ 0 → StrictOracle x (pick x)) := by
  have hw := h.w_pos he hb p hcap (hz.le.trans h.upper)
  have hz' : 0 < dot x z := hz.symm ▸ h.positive he
  have hy' : 0 ≤ dot x y := by linarith
  have hc : pick x = 0 := by
    rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [pick, not_lt.mpr hy', not_lt.mpr hz'.le]
  have hm : move x = 0 := by simp [move, hc]
  rw [hm, hc]
  refine ⟨rfl, ⟨Or.inl rfl, ?_, fun _ ↦ rfl⟩, line_origin x, ?_⟩
  · intro r hr
    rw [dot_zero]
    rcases p.vertices hr with rfl | rfl | rfl | rfl
    · exact (dot_zero x).ge
    · exact hy'
    · exact hz'.le
    · exact hw.le
  · intro hne
    refine ⟨Or.inl rfl, ?_⟩
    intro r hr hr'
    rw [dot_zero]
    rcases p.vertices hr with rfl | rfl | rfl | rfl
    · exact (hr' rfl).elim
    · linarith only [lt_of_le_of_ne ha hne, hy]
    · exact hz'
    · exact hw

private theorem Stage.exit {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) (hb : e ≤ 1 / 16) (ha : a ≤ 0) :
    FirstHit e (n + 2) ∧ (a ≠ 0 → TieFree e (n + 2)) := by
  obtain ⟨hm, ho, hl, ht⟩ := stop_step he hb h.support h.pair h.price ha h.cap h.orth
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · obtain ⟨hnz, hf, hv, hline⟩ := h.before i hi'
      exact ⟨hnz, hf, strict_oracle hv, hline⟩
    · exact ⟨h.support.nonzero he, h.support.feasible, ho, hl⟩
  · intro hne i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · exact (h.before i hi').2.2.1
    · exact ht hne

/-! ## Finite termination and logarithmic bounds -/

private theorem gamma_inv (n : ℕ) : (3 / 5 : ℝ) ^ n = ((5 / 3 : ℝ) ^ n)⁻¹ := by
  rw [← inv_pow]
  norm_num

private theorem lower_bound {e : ℝ} (he : 0 < e) {n : ℕ} (h : lower e n ≤ 0) :
    1 + 4 / (45 * e) ≤ (5 / 3) ^ n := by
  have heq : 1 + 4 / (45 * e) = (2 * e + 45 / 2 * e ^ 2) / (45 / 2 * e ^ 2) := by
    field_simp
    ring
  unfold lower at h
  rw [sub_nonpos, gamma_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  rw [heq, div_le_iff₀ (by positivity), mul_comm ((5 / 3 : ℝ) ^ n)]
  exact h

private theorem upper_bound {e : ℝ} (he : 0 < e) {n : ℕ} (h : 0 < upper e n) :
    (5 / 3) ^ n < 1 + 6 / (5 * e) := by
  have heq : 1 + 6 / (5 * e) = (3 * e + 5 / 2 * e ^ 2) / (5 / 2 * e ^ 2) := by
    field_simp
    ring
  unfold upper at h
  rw [sub_pos, gamma_inv, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h
  rw [heq, lt_div_iff₀ (by positivity), mul_comm]
  exact h

private theorem exists_exit {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    ∃ n a y z, Stage e n a y z ∧ a ≤ 0 := by
  by_contra hnone
  have pos : ∀ n a y z, Stage e n a y z → 0 < a :=
    fun n a y z h ↦ lt_of_not_ge (fun ha ↦ hnone ⟨n, a, y, z, h, ha⟩)
  have all : ∀ n, ∃ a y z, Stage e n a y z := by
    intro n
    induction n with
    | zero => exact ⟨_, _, _, initial he hb⟩
    | succ n ih =>
      obtain ⟨a, y, z, h⟩ := ih
      exact ⟨_, _, _, h.advance he hb (pos n a y z h)⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 + 6 / (5 * e))
    (show (1 : ℝ) < 5 / 3 by norm_num)
  obtain ⟨a, y, z, h⟩ := all N
  exact (not_lt.mpr hN.le) (upper_bound he ((pos N a y z h).trans_le h.hi))

open Real (log)

/-- Explicit bounds, including the last step to the origin. -/
def Bounds (e : ℝ) (T : ℕ) : Prop :=
  2 + log (1 + 4 / (45 * e)) / log (5 / 3) ≤ (T : ℝ) ∧
  T ≤ 2 + ⌈log (1 + 6 / (5 * e)) / log (5 / 3)⌉₊

private theorem logbase_pos : 0 < log (5 / 3) := Real.log_pos (by norm_num)

private theorem Stage.bounds {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) (ha : a ≤ 0) : Bounds e (n + 2) := by
  constructor
  · have hl := Real.log_le_log (by positivity) (lower_bound he (h.lo.trans ha))
    rw [Real.log_pow] at hl
    push_cast
    linarith only [(div_le_iff₀ logbase_pos).mpr hl]
  · cases n with
    | zero => simp
    | succ n =>
      have hu := Real.log_lt_log (by positivity) (upper_bound he (h.prior n (by omega)))
      rw [Real.log_pow] at hu
      have hk := Nat.lt_ceil.mpr ((lt_div_iff₀ logbase_pos).mpr hu)
      omega

private theorem Stage.last_ratio {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) : 8 / 35 ≤ q (orbit e (n + 1)) / q (start e) := by
  rw [q_start, le_div_iff₀ (by positivity)]
  linarith only [h.support.q_lower he]

/-- In particular, the error in the leading logarithmic asymptotic is bounded by four. -/
theorem Bounds.log_error {e : ℝ} {T : ℕ} (h : Bounds e T) (he : 0 < e) (hb : e ≤ 1 / 16) :
    |(T : ℝ) - log (1 / e) / log (5 / 3)| ≤ 4 := by
  have h₁ : 1 / e ≤ (5 / 3) ^ 6 * (1 + 4 / (45 * e)) := by
    field_simp
    linarith
  have h₂ : 1 + 6 / (5 * e) ≤ 5 / 3 * (1 / e) := by
    field_simp
    linarith
  have hl := Real.log_le_log (by positivity) h₁
  have hu := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  have hlo := (div_le_iff₀ logbase_pos).mp (le_sub_iff_add_le'.mpr h.1)
  have harg : 0 ≤ log (1 + 6 / (5 * e)) / log (5 / 3) :=
    div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) logbase_pos.le
  have hh := Nat.cast_le (α := ℝ) |>.mpr h.2
  push_cast at hh hl
  have hhi := (lt_div_iff₀ logbase_pos).mp (show (T : ℝ) - 3 <
      log (1 + 6 / (5 * e)) / log (5 / 3) by
    linarith only [hh, Nat.ceil_lt_add_one harg])
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add', ← le_sub_iff_add_le',
    div_le_iff₀ logbase_pos]
  constructor
  · linarith only [hl, hlo]
  · rw [← sub_le_iff_le_add, le_div_iff₀ logbase_pos]
    linarith only [hu, hhi]

/-! ## Rational starts and the exclusion of ties -/

private def RatPoint (x : Point) : Prop :=
  ∃ a b c : ℚ, x = ((a : ℝ), (b : ℝ), (c : ℝ))

private theorem rat_zero : RatPoint 0 := by
  exact ⟨0, 0, 0, by simp [Prod.ext_iff]⟩

private theorem rat_pick (x : Point) : RatPoint (pick x) := by
  unfold pick
  split
  · exact ⟨1, 2, 0, by norm_num [u]⟩
  · split
    · exact ⟨1, -2, 0, by norm_num [v]⟩
    · exact rat_zero

private theorem RatPoint.move {x : Point} (h : RatPoint x) : RatPoint (move x) := by
  unfold FrankWolfe.Tetra.move
  split
  · exact rat_zero
  · generalize hp : pick x = y
    have hy := rat_pick x
    rw [hp] at hy
    obtain ⟨a, b, c, rfl⟩ := h
    obtain ⟨d, f, g, rfl⟩ := hy
    let Q := a * a + b * b + c * c
    let S := a * d + b * f + c * g
    let t := (Q + -S) / (5 + Q + 2 * -S)
    refine ⟨(1 - t) * a + t * d, (1 - t) * b + t * f, (1 - t) * c + t * g, ?_⟩
    unfold t Q S
    push_cast
    rfl

private theorem rat_orbit (m n : ℕ) : RatPoint (orbit (1 / m) n) := by
  induction n with
  | zero =>
    exact ⟨-2 * (1 / m), 1 / m, 3 * (1 / m), by push_cast; rfl⟩
  | succ n h => exact h.move

private def Plane (e : ℝ) (x : Point) : Prop := (1 + 2 * e) * x.2.2 = 3 * e * (1 - x.1)

private theorem Plane.blend {e : ℝ} {x y : Point} (hx : Plane e x) (hy : Plane e y)
    (t : ℝ) : Plane e (blend x y t) := by
  simp only [Plane, FrankWolfe.Tetra.blend] at *
  linarith only [congrArg (fun r : ℝ ↦ (1 - t) * r) hx, congrArg (fun r : ℝ ↦ t * r) hy]

private theorem move_zero : move 0 = 0 := by
  simp [move, pick, dot, u, v]

private theorem plane_orbit (e : ℝ) (n : ℕ) : orbit e n = 0 ∨ Plane e (orbit e n) := by
  induction n with
  | zero =>
    right
    simp only [orbit, start, Plane]
    ring
  | succ n ih =>
    rw [orbit]
    rcases ih with h | h
    · exact Or.inl (by rw [h, move_zero])
    · unfold move
      split
      · exact Or.inl rfl
      · rename_i hne
        right
        apply h.blend
        unfold pick at *
        split
        · norm_num [Plane, u]
        · split
          · norm_num [Plane, v]
          · rename_i hu hv
            exact (hne (by rw [if_neg hu, if_neg hv])).elim

/-- Eliminate the first coordinate using the invariant plane and complete the square. -/
private theorem tie_square {x y z : Point} {m : ℕ} (p : Pair y z) (hy : dot x y = 0)
    (hz : dot x z = q x) (hp : (m + 2 : ℝ) * x.2.2 = 3 * (1 - x.1)) :
    (((5 * (m + 2 : ℝ) ^ 2 + 36) * x.2.2 - 3 * (m + 2)) / 6) ^ 2 =
      4 * (m + 2 : ℝ) ^ 2 + 27 := by
  have hq : 4 * q x = 5 * x.1 ^ 2 + 4 * x.2.2 ^ 2 := by
    have hprod := congrArg (fun r : ℝ ↦ r * dot x z) hy
    rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [q, u, v, dot] at hprod ⊢ <;> linarith only [hprod]
  have hpoly : 5 * x.1 ^ 2 - 8 * x.1 + 4 * x.2.2 ^ 2 = 0 := by
    linarith only [p.sum x, hy, hz, hq]
  have hsub : x.1 = 1 - (m + 2 : ℝ) * x.2.2 / 3 := by
    linarith only [hp]
  rw [hsub] at hpoly
  linarith only [congrArg (fun r : ℝ ↦ (5 * (m + 2 : ℝ) ^ 2 + 36) * r) hpoly]

/-- The discriminant factor lies strictly between consecutive integer squares. -/
private theorem no_square {m : ℕ} (hm : 16 ≤ m) : ¬IsSquare (4 * (m + 2) ^ 2 + 27) := by
  rintro ⟨k, hk⟩
  by_cases h : k ≤ 2 * (m + 2)
  · nlinarith only [hk, Nat.mul_le_mul h h]
  · have h' : 2 * (m + 2) + 1 ≤ k := by omega
    nlinarith only [hk, Nat.mul_le_mul h' h', hm]

private theorem tie_impossible {m : ℕ} (hm : 16 ≤ m) {x y z : Point} (p : Pair y z)
    (hr : RatPoint x) (hp : Plane (1 / m) x) (hz : dot x z = q x) : dot x y ≠ 0 := by
  intro hy
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp' : (m + 2 : ℝ) * x.2.2 = 3 * (1 - x.1) := by
    unfold Plane at hp
    field_simp at hp
    linarith only [hp]
  have hs := tie_square p hy hz hp'
  obtain ⟨a, b, c, rfl⟩ := hr
  apply no_square hm
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨((5 * (m + 2 : ℚ) ^ 2 + 36) * c - 3 * (m + 2)) / 6, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [← sq]
  exact hs.symm

private theorem Stage.no_tie {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) {m : ℕ} (hm : 16 ≤ m) (hem : e = 1 / m) : a ≠ 0 := by
  subst e
  have hp := (plane_orbit (1 / m) (n + 1)).resolve_left (h.support.nonzero he)
  intro ha
  apply tie_impossible hm h.pair (rat_orbit m (n + 1)) hp h.orth
  rw [h.price, ha, neg_zero]

/-- Both prices in `[0,14e²]` force the first two coordinates to be of order `e²`. -/
private theorem last_xy {e : ℝ} {x y z : Point} (p : Pair y z) (h₁ : 0 ≤ dot x y)
    (h₂ : dot x y ≤ 14 * e ^ 2) (h₃ : 0 ≤ dot x z) (h₄ : dot x z ≤ 14 * e ^ 2) :
    0 ≤ x.1 ∧ x.1 ≤ 14 * e ^ 2 ∧ -(7 * e ^ 2) ≤ x.2.1 ∧ x.2.1 ≤ 7 * e ^ 2 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [dot, u, v] at h₁ h₂ h₃ h₄ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem last_z {e : ℝ} {x : Point} (he : 0 < e) (hb : e ≤ 1 / 16)
    (hp : Plane e x) (hx : 0 ≤ x.1) (hx' : x.1 ≤ 14 * e ^ 2) :
    3 * e - 9 * e ^ 2 ≤ x.2.2 ∧ x.2.2 ≤ 3 * e := by
  unfold Plane at hp
  have htop : x.2.2 ≤ 3 * e := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1 + 2 * e by positivity)).mp
    linarith only [hp, mul_nonneg he.le hx, sq_nonneg e]
  refine ⟨?_, htop⟩
  linarith only [hp, mul_le_mul_of_nonneg_left hx' he.le, mul_le_mul_of_nonneg_left htop he.le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg e), sq_nonneg e]

private theorem last_ratio_error {e : ℝ} {x : Point} (he : 0 < e) (hb : e ≤ 1 / 16)
    (hp : Plane e x) (hx : 0 ≤ x.1) (hx' : x.1 ≤ 14 * e ^ 2)
    (hy : -(7 * e ^ 2) ≤ x.2.1) (hy' : x.2.1 ≤ 7 * e ^ 2) :
    |q x / q (start e) - 9 / 14| ≤ 4 * e := by
  obtain ⟨hz, hz'⟩ := last_z he hb hp hx hx'
  have hz₀ : 0 ≤ x.2.2 := by
    linarith only [hz, mul_le_mul_of_nonneg_left hb he.le, he]
  rw [abs_sub_le_iff, q_start]
  unfold q dot
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hx hx' 2, sq_le_sq' hy hy', pow_le_pow_left₀ hz₀ hz' 2,
      mul_le_mul_of_nonneg_right hb (show 0 ≤ e ^ 3 by positivity), show 0 < e ^ 3 by positivity]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hz he.le, sq_nonneg (x.2.2 - 3 * e),
      sq_nonneg x.1, sq_nonneg x.2.1, show 0 < e ^ 3 by positivity]

private theorem Stage.ratio_error {e a : ℝ} {n : ℕ} {y z : Point} (h : Stage e n a y z)
    (he : 0 < e) (hb : e ≤ 1 / 16) (ha : a ≤ 0) :
    |q (orbit e (n + 1)) / q (start e) - 9 / 14| ≤ 4 * e := by
  have hp := (plane_orbit e (n + 1)).resolve_left (h.support.nonzero he)
  obtain ⟨hx, hx', hy, hy'⟩ := last_xy h.pair (by linarith only [ha, h.price])
    h.cap (h.orth.ge.trans' (q_nonneg _)) (h.orth.le.trans h.support.upper)
  exact last_ratio_error he hb hp hx hx' hy hy'

/-! ## First hitting times and arbitrary oracle choices -/

/-- All conclusions on the explicit orbit hold for the same first hitting time.
The last clause includes every dyadic start `e = 2⁻ᵏ` for `k ≥ 4`. -/
theorem tetrahedron {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) :
    ∃ T : ℕ, FirstHit e T ∧ Bounds e T ∧
      |(T : ℝ) - log (1 / e) / log (5 / 3)| ≤ 4 ∧
      8 / 35 ≤ q (orbit e (T - 1)) / q (start e) ∧
      |q (orbit e (T - 1)) / q (start e) - 9 / 14| ≤ 4 * e ∧
      ∀ m : ℕ, 16 ≤ m → e = 1 / m → TieFree e T := by
  obtain ⟨n, a, y, z, h, ha⟩ := exists_exit he hb
  obtain ⟨hhit, hstrict⟩ := h.exit he hb ha
  have hbounds := h.bounds he ha
  exact ⟨n + 2, hhit, hbounds, hbounds.log_error he hb, h.last_ratio he,
    h.ratio_error he hb ha, fun _ hm hem ↦ hstrict (h.no_tie he hm hem)⟩

theorem FirstHit.run {e : ℝ} {T : ℕ} (h : FirstHit e T) : RunTo e (orbit e) T := by
  refine ⟨rfl, ?_⟩
  intro i hi _
  obtain ⟨_, _, ⟨hv, hmin, _⟩, hl⟩ := h.2 i hi
  exact ⟨_, hv, hmin, hl⟩

theorem FirstHit.hits {e : ℝ} {T : ℕ} (h : FirstHit e T) : Hits (orbit e) T :=
  ⟨h.1, fun i hi ↦ (h.2 i hi).1⟩

theorem Hits.unique {xs : ℕ → Point} {T U : ℕ} (h : Hits xs T) (g : Hits xs U) : T = U := by
  rcases lt_trichotomy T U with hlt | heq | hgt
  · exact (g.2 T hlt h.1).elim
  · exact heq
  · exact (h.2 U hgt g.1).elim

private theorem midpoint_identity (x y : Point) (s t : ℝ) :
    q (blend x y s - blend x y t) =
      2 * q (blend x y s) + 2 * q (blend x y t) - 4 * q (blend x y ((s + t) / 2)) := by
  simp only [q, dot, blend, Prod.fst_sub, Prod.snd_sub]
  ring

theorem LineMin.unique {x y z z' : Point} (h : LineMin x y z) (g : LineMin x y z') :
    z = z' := by
  obtain ⟨⟨s, hs, hs', rfl⟩, hmin⟩ := h
  obtain ⟨⟨t, ht, ht', rfl⟩, gmin⟩ := g
  have h₀ : 0 ≤ (s + t) / 2 := by linarith
  have h₁ : (s + t) / 2 ≤ 1 := by linarith
  apply sub_eq_zero.mp
  apply (q_zero_iff _).mp
  apply le_antisymm _ (q_nonneg _)
  rw [midpoint_identity]
  linarith only [hmin _ h₀ h₁, gmin _ h₀ h₁]

theorem Step.unique_of_strict {x y z z' : Point} (h : Step x z) (hy : StrictOracle x y)
    (hl : LineMin x y z') : z = z' := by
  obtain ⟨r, hr, hmin, hline⟩ := h
  have heq : r = y := by
    by_contra hne
    exact not_lt_of_ge (hmin y hy.1) (hy.2 r hr hne)
  subst r
  exact hline.unique hl

theorem RunTo.restrict {e : ℝ} {T U : ℕ} {xs : ℕ → Point} (h : RunTo e xs T) (hU : U ≤ T) :
    RunTo e xs U := ⟨h.1, fun i hi ↦ h.2 i (hi.trans_le hU)⟩

private theorem RunTo.agree {e : ℝ} {T : ℕ} {xs : ℕ → Point} (hr : RunTo e xs T)
    (h : ∀ i < T, orbit e i ≠ 0 ∧ Feasible (orbit e i) ∧
      StrictOracle (orbit e i) (pick (orbit e i)) ∧ LineMin (orbit e i) (pick (orbit e i))
        (orbit e (i + 1))) : ∀ i ≤ T, xs i = orbit e i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact hr.1
    | succ i =>
      have hi' := Nat.lt_of_succ_le hi
      have hbefore : ∀ j ≤ i, xs j ≠ 0 := by
        intro j hj
        rw [ih j (Nat.lt_succ_of_le hj) (hj.trans hi'.le)]
        exact (h j (hj.trans_lt hi')).1
      have hstep := hr.2 i hi' hbefore
      rw [ih i (Nat.lt_succ_self i) hi'.le] at hstep
      obtain ⟨_, _, ht, hl⟩ := h i hi'
      exact hstep.unique_of_strict ht hl

/-- Uniqueness of every point up to and including the hit, with arbitrary tie-breaking. -/
theorem FirstHit.all_runs {e : ℝ} {T : ℕ} (h : FirstHit e T) (ht : TieFree e T)
    (xs : ℕ → Point) (hr : RunTo e xs T) :
    (∀ i ≤ T, xs i = orbit e i) ∧ Hits xs T := by
  have agree : ∀ i ≤ T, xs i = orbit e i := by
    apply hr.agree
    intro i hi
    obtain ⟨hne, hf, _, hl⟩ := h.2 i hi
    exact ⟨hne, hf, ht i hi, hl⟩
  refine ⟨agree, (agree T le_rfl).trans h.1, ?_⟩
  intro i hi
  rw [agree i hi.le]
  exact (h.2 i hi).1

/-- The same hit and residual estimates apply to every run from a reciprocal integer start. -/
theorem reciprocal (m : ℕ) (hm : 16 ≤ m) :
    let e : ℝ := 1 / m
    ∃ T : ℕ, FirstHit e T ∧ TieFree e T ∧ Bounds e T ∧
      ∀ xs, RunTo e xs T → (∀ i ≤ T, xs i = orbit e i) ∧ Hits xs T ∧
        8 / 35 ≤ q (xs (T - 1)) / q (start e) ∧
        |q (xs (T - 1)) / q (start e) - 9 / 14| ≤ 4 * e := by
  have hm' : 16 ≤ (m : ℝ) := by exact_mod_cast hm
  have he : 0 < (1 / m : ℝ) := one_div_pos.mpr (by linarith)
  have hb : 1 / (m : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hm'
  obtain ⟨T, h, hbounds, _, hl, hr, hu⟩ := tetrahedron he hb
  have ht := hu m hm rfl
  refine ⟨T, h, ht, hbounds, ?_⟩
  intro xs hs
  obtain ⟨heq, hh⟩ := h.all_runs ht xs hs
  refine ⟨heq, hh, ?_⟩
  rw [heq _ (Nat.sub_le T 1)]
  exact ⟨hl, hr⟩

def dyadic (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ k

private theorem dyadic_bound {k : ℕ} (hk : 4 ≤ k) : dyadic k ≤ 1 / 16 :=
  one_div_le_one_div_of_le (by norm_num) (by
    have h := pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) hk
    norm_num at h
    exact h)

/-- The choice `k = N+5` guarantees more than `N` steps for every allowed run on the
same rational tetrahedron. Both existence and the universal statement are included. -/
theorem unbounded (N : ℕ) :
    let e := dyadic (N + 5)
    ∃ T : ℕ, N < T ∧ FirstHit e T ∧ TieFree e T ∧ Bounds e T ∧
      ∀ xs, RunTo e xs T → (∀ i ≤ T, xs i = orbit e i) ∧ Hits xs T ∧
        8 / 35 ≤ q (xs (T - 1)) / q (start e) ∧
        |q (xs (T - 1)) / q (start e) - 9 / 14| ≤ 4 * e := by
  have hk : 4 ≤ N + 5 := by omega
  have hm : 16 ≤ (2 : ℕ) ^ (N + 5) :=
    calc
      16 = (2 : ℕ) ^ 4 := by norm_num
      _ ≤ 2 ^ (N + 5) := pow_le_pow_right₀ (by norm_num) hk
  have h := reciprocal _ hm
  dsimp only at h
  push_cast at h
  obtain ⟨T, hhit, hstrict, hbounds, hr⟩ := h
  refine ⟨T, ?_, hhit, hstrict, hbounds, hr⟩
  have he : 0 < dyadic (N + 5) := by unfold dyadic; positivity
  have hlo := (abs_le.mp (hbounds.log_error he (dyadic_bound hk))).1
  have hlog : (N : ℝ) + 5 ≤ log (1 / dyadic (N + 5)) / log (5 / 3) := by
    rw [le_div_iff₀ logbase_pos, dyadic, one_div_one_div, Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num))
      (by positivity)
  unfold dyadic at hlog
  exact_mod_cast (show (N : ℝ) < T by linarith only [hlo, hlog])

/-- Even before the last step the objective can still be a fixed fraction of the initial
value. Hence no geometric *relative* error estimate works uniformly over starts. -/
theorem no_uniform_relative_rate (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (h₁ : r < 1) :
    ∃ k T : ℕ, 4 ≤ k ∧ FirstHit (dyadic k) T ∧ TieFree (dyadic k) T ∧
      C * r ^ (T - 1) * q (start (dyadic k)) < q (orbit (dyadic k) (T - 1)) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < (8 / 35 : ℝ) / (C + 1) by positivity) h₁
  obtain ⟨T, hT, hhit, hstrict, _, hall⟩ := unbounded N
  refine ⟨N + 5, T, by omega, hhit, hstrict, ?_⟩
  have hq : 0 < q (start (dyadic (N + 5))) := by
    rw [q_start, dyadic]
    positivity
  have hdec := pow_le_pow_of_le_one hr h₁.le (show N ≤ T - 1 by omega)
  have hsmall : C * r ^ (T - 1) < 8 / 35 := by
    rw [lt_div_iff₀ (by positivity)] at hN
    linarith only [hN, mul_le_mul_of_nonneg_left hdec hC, pow_nonneg hr N]
  exact (lt_div_iff₀ hq).mp (hsmall.trans_le (hall _ hhit.run).2.2.1)

/-! ## An arbitrary choice at the possible final tie -/

private theorem tie_alternate {e : ℝ} {x y z r : Point} (he : 0 < e) (hb : e ≤ 1 / 16)
    (h : Support e x) (p : Pair y z) (hp : Plane e x) (hy : dot x y = 0)
    (hz : dot x z = q x) (hl : LineMin x y r) :
    r ≠ 0 ∧ StrictOracle r 0 ∧ 8 / 35 ≤ q r / q (start e) ∧
    |q r / q (start e) - 9 / 14| ≤ 4 * e := by
  have hq := h.positive he
  obtain ⟨ht, h₁, htq⟩ := fraction_spec hq (le_refl (0 : ℝ))
  obtain ⟨hline, horth⟩ := projection p.scores.1 (show dot x y = -0 by simpa) hq le_rfl
  have heq := hl.unique hline
  have hs : Support e r := heq.symm ▸ h.advance hb p ht.le h₁.le hline
  have hr : dot r z = 2 * fraction (q x) 0 := by
    rw [heq, dot_blend, p.scores.2.1, hz]
    linarith only [htq]
  have hr₁ : dot r z ≤ 14 * e ^ 2 := by
    rw [heq, dot_blend, p.scores.2.1, hz]
    linarith only [mul_nonneg ht.le hq.le, ht, h.upper]
  have hr₂ : 0 < dot r z := by rw [hr]; positivity
  have hr₃ : dot r y = q r := by rw [heq]; exact horth
  have hr₄ : 0 < dot r y := hr₃.symm ▸ hs.positive he
  have hr₅ : dot r y ≤ 14 * e ^ 2 := hr₃.le.trans hs.upper
  have hw := hs.w_pos he hb p hr₅ hr₁
  refine ⟨hs.nonzero he, ⟨Or.inl rfl, ?_⟩, ?_, ?_⟩
  · intro s hv hs'
    rw [dot_zero]
    rcases p.vertices hv with rfl | rfl | rfl | rfl
    · exact (hs' rfl).elim
    · exact hr₄
    · exact hr₂
    · exact hw
  · rw [q_start, le_div_iff₀ (by positivity)]
    linarith only [hs.q_lower he]
  · have hp' : Plane e r := by
      rw [heq]
      apply hp.blend
      rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Plane, u, v]
    obtain ⟨hx, hx', hy', hy''⟩ := last_xy p hr₄.le hr₅ hr₂.le hr₁
    exact last_ratio_error he hb hp' hx hx' hy' hy''

private theorem Stage.last_step {e a : ℝ} {n : ℕ} {y z r : Point} (h : Stage e n a y z)
    (he : 0 < e) (hb : e ≤ 1 / 16) (ha : a ≤ 0) (hs : Step (orbit e (n + 1)) r) :
    r = 0 ∨ r ≠ 0 ∧ StrictOracle r 0 ∧ 8 / 35 ≤ q r / q (start e) ∧
    |q r / q (start e) - 9 / 14| ≤ 4 * e := by
  obtain ⟨s, hv, hmin, hl⟩ := hs
  have hnp := hmin 0 (Or.inl rfl)
  rw [dot_zero] at hnp
  have hw := h.support.w_pos he hb h.pair h.cap (h.orth.le.trans h.support.upper)
  rcases h.pair.vertices hv with rfl | rfl | rfl | rfl
  · exact Or.inl (hl.unique (line_origin _))
  · have hp := (plane_orbit e (n + 1)).resolve_left (h.support.nonzero he)
    exact Or.inr (tie_alternate he hb h.support h.pair hp
      (by linarith only [h.price, hnp, ha]) h.orth hl)
  · exact (not_le.mpr (h.orth.symm ▸ h.support.positive he) hnp).elim
  · exact (not_le.mpr hw hnp).elim

/-- For an arbitrary real parameter and arbitrary tie-breaking the hit can be delayed
by at most one step. The two residual estimates hold with the actual hitting time. -/
theorem FirstHit.arbitrary_runs {e : ℝ} {T : ℕ} (h : FirstHit e T)
    (he : 0 < e) (hb : e ≤ 1 / 16) (xs : ℕ → Point) (hr : RunTo e xs (T + 1)) :
    (∀ i < T, xs i = orbit e i) ∧
    ∃ U : ℕ, (U = T ∨ U = T + 1) ∧ Hits xs U ∧
      |(U : ℝ) - log (1 / e) / log (5 / 3)| ≤ 5 ∧
      8 / 35 ≤ q (xs (U - 1)) / q (start e) ∧
      |q (xs (U - 1)) / q (start e) - 9 / 14| ≤ 4 * e := by
  obtain ⟨n, a, y, z, hs, ha⟩ := exists_exit he hb
  have hT := h.hits.unique (hs.exit he hb ha).1.hits
  subst T
  have agree := (hr.restrict (show n + 1 ≤ n + 2 + 1 by omega)).agree hs.before
  have prior : ∀ i < n + 2, xs i ≠ 0 := by
    intro i hi
    rw [agree i (by omega)]
    exact (h.2 i hi).1
  have hstep := hr.2 (n + 1) (by omega) (fun j hj ↦ prior j (by omega))
  rw [agree _ le_rfl] at hstep
  have hlog := (hs.bounds he ha).log_error he hb
  refine ⟨fun i hi ↦ agree i (by omega), ?_⟩
  rcases hs.last_step he hb ha hstep with hzero | ⟨hne, hstrict, hlo, herr⟩
  · refine ⟨n + 2, Or.inl rfl, ⟨hzero, prior⟩, hlog.trans (by norm_num), ?_⟩
    rw [agree _ (by omega)]
    exact ⟨hs.last_ratio he, hs.ratio_error he hb ha⟩
  · have prior' : ∀ j ≤ n + 2, xs j ≠ 0 := by
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact prior j hlt
      · exact hne
    have hlast := hr.2 (n + 2) (by omega) prior'
    have hz := hlast.unique_of_strict hstrict (line_origin _)
    refine ⟨n + 2 + 1, Or.inr rfl, ⟨hz, fun j hj ↦ prior' j (by omega)⟩, ?_, hlo, herr⟩
    rw [abs_le] at hlog ⊢
    push_cast at hlog ⊢
    constructor <;> linarith only [hlog.1, hlog.2]

theorem FirstHit.at_origin {e : ℝ} {T i : ℕ} (h : FirstHit e T) (hi : T ≤ i) :
    orbit e i = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact h.1
  | succ i _ ih => rw [orbit, ih, move_zero]

/-- The explicit sequence is also valid as an untruncated run that stays at the optimum. -/
theorem orbit_valid {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) (i : ℕ) :
    Feasible (orbit e i) ∧ Oracle (orbit e i) (pick (orbit e i)) ∧
    LineMin (orbit e i) (pick (orbit e i)) (orbit e (i + 1)) := by
  obtain ⟨T, h, _⟩ := tetrahedron he hb
  rcases lt_or_ge i T with hi | hi
  · exact (h.2 i hi).2
  · rw [h.at_origin hi, h.at_origin (show T ≤ i + 1 by omega)]
    have hp : pick 0 = 0 := by simp [pick, dot, u, v]
    rw [hp]
    exact ⟨vertex_feasible (Or.inl rfl), ⟨Or.inl rfl, fun z _ ↦ by simp [dot], fun _ ↦ rfl⟩,
      line_origin _⟩

end FrankWolfe.Tetra
end
