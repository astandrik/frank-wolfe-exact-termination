import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform finite termination of planar Frank–Wolfe at an optimal vertex

The polygon is the convex hull of a finite set of atoms. The theorem
`PlanarFW.Quadratic.uniform_hitting` covers every positive-definite quadratic on the plane
whose minimum is attained at a vertex. Each step chooses one minimizing atom with arbitrary
tie resolution and minimizes the objective exactly on the segment to that atom.

In normalized coordinates the vertex is the origin and the objective is the squared
Euclidean norm plus a linear form. Once the objective is small, successive nonzero choices
are strictly ordered by an oriented slope. Both the time to enter that sublevel and the
number of available slopes are independent of the starting point. The final section proves
the change of coordinates, including its effect on every oracle and line-search comparison.
-/

noncomputable section

namespace PlanarFW

abbrev Point := ℝ × ℝ

def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

def det (x y : Point) : ℝ := x.1 * y.2 - x.2 * y.1

def sqNorm (x : Point) : ℝ := dot x x

def obj (b x : Point) : ℝ := sqNorm x + 2 * dot b x

/-- Pairing with half the gradient of the objective at `x`. -/
def price (b x a : Point) : ℝ := dot x a + dot b a

def mix (x a : Point) (t : ℝ) : Point := x + t • (a - x)

def polygon (A : Finset Point) : Set Point := convexHull ℝ (A : Set Point)

/-- One exact step with a single minimizing atom, without a prescribed tie rule. -/
structure ExactStep (A : Finset Point) (f : Point → ℝ) (cost : Point → Point → ℝ)
    (x u y : Point) : Prop where
  mem : u ∈ A
  oracle : ∀ a ∈ A, cost x u ≤ cost x a
  segment : ∃ t ∈ Set.Icc (0 : ℝ) 1, y = mix x u t
  best : ∀ t ∈ Set.Icc (0 : ℝ) 1, f y ≤ f (mix x u t)

abbrev Step (A : Finset Point) (b x u y : Point) : Prop :=
  ExactStep A (obj b) (price b) x u y

variable {A : Finset Point} {b h x y u v : Point}

@[simp] lemma dot_zero (x : Point) : dot x 0 = 0 := by simp [dot]

@[simp] lemma zero_dot (x : Point) : dot 0 x = 0 := by simp [dot]

@[simp] lemma obj_zero (b : Point) : obj b 0 = 0 := by simp [obj, sqNorm]

@[simp] lemma mix_zero (x u : Point) : mix x u 0 = x := by simp [mix]

@[simp] lemma mix_one (x u : Point) : mix x u 1 = u := by simp [mix]

lemma sqNorm_nonneg (x : Point) : 0 ≤ sqNorm x := by
  unfold sqNorm dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma sqNorm_pos (hx : x ≠ 0) : 0 < sqNorm x := by
  by_contra! hn
  apply hx
  unfold sqNorm dot at hn
  apply Prod.ext
  · change x.1 = 0
    nlinarith [sq_nonneg x.2]
  · change x.2 = 0
    nlinarith [sq_nonneg x.1]

lemma dot_mix (h x u : Point) (t : ℝ) :
    dot h (mix x u t) = (1 - t) * dot h x + t * dot h u := by
  simp [dot, mix]
  ring

lemma obj_mix (b x u : Point) (t : ℝ) :
    obj b (mix x u t) = obj b x + 2 * t * (price b x u - price b x x) +
      t ^ 2 * sqNorm (u - x) := by
  simp [obj, sqNorm, dot, mix, price]
  ring

/-- An endpoint minimizing on the whole segment has nonnegative directional derivative. -/
lemma variational (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, obj b x ≤ obj b (mix x u t)) :
    price b x x ≤ price b x u := by
  by_contra! hlt
  let g := price b x x - price b x u
  let q := sqNorm (u - x)
  have hg : 0 < g := sub_pos.mpr hlt
  have hq : 0 ≤ q := sqNorm_nonneg _
  have hd := add_pos_of_pos_of_nonneg hg hq
  let t := g / (g + q)
  have ht : 0 < t := div_pos hg hd
  have ht' : t ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right hq)
  have he : t * (g + q) = g := div_mul_cancel₀ _ hd.ne'
  have hneg : t * q < 2 * g := by nlinarith [mul_pos ht hg]
  have hc := hm t ⟨ht.le, ht'⟩
  rw [obj_mix] at hc
  have hs := mul_lt_mul_of_pos_left hneg ht
  dsimp only [g, q] at hs
  linarith only [hs, hc]

lemma atom_mem (hu : u ∈ A) : u ∈ polygon A :=
  subset_convexHull ℝ (A : Set Point) hu

lemma mix_mem (hx : x ∈ polygon A) (hu : u ∈ A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mix x u t ∈ polygon A :=
  (convex_convexHull ℝ (A : Set Point)).add_smul_sub_mem hx (atom_mem hu) ht

lemma Step.feasible (hs : Step A b x u y) (hx : x ∈ polygon A) : y ∈ polygon A := by
  obtain ⟨t, ht, rfl⟩ := hs.segment
  exact mix_mem hx hs.mem ht

lemma Step.descent (hs : Step A b x u y) : obj b y ≤ obj b x := by
  simpa using hs.best 0 ⟨le_rfl, zero_le_one⟩

lemma Step.nonpos (hs : Step A b x u y) (hA : 0 ∈ A) : price b x u ≤ 0 := by
  simpa [price] using hs.oracle 0 hA

/-- Normalization of an exposing functional at the origin. -/
def Exposes (A : Finset Point) (h : Point) : Prop :=
  ∀ a ∈ A, a ≠ 0 → 1 ≤ dot h a

lemma exists_exposer (he : (0 : Point) ∈ (polygon A).extremePoints ℝ) :
    ∃ h, Exposes A h := by
  let S := (A : Set Point) \ {(0 : Point)}
  by_cases hs : S.Nonempty
  · have hc : IsCompact (convexHull ℝ S) := A.finite_toSet.sdiff.isCompact_convexHull ℝ
    have hcont : Continuous sqNorm :=
      (continuous_fst.mul continuous_fst).add (continuous_snd.mul continuous_snd)
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn (hs.mono (subset_convexHull ℝ S)) hcont.continuousOn
    have hz : p ≠ 0 := by
      intro heq
      have hcv : Convex ℝ (polygon A) := convex_convexHull ℝ _
      have he' := hcv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he
      have hsub : S ⊆ polygon A \ {(0 : Point)} := fun _ ha ↦ ⟨atom_mem ha.1, ha.2⟩
      apply he'.2
      exact heq ▸ convexHull_mono hsub hp
    have hpos := sqNorm_pos hz
    refine ⟨(sqNorm p)⁻¹ • p, ?_⟩
    intro u hu hu0
    have hu' := subset_convexHull ℝ S (show u ∈ S from ⟨hu, hu0⟩)
    have hpu : price 0 p p ≤ price 0 p u := by
      apply variational
      intro t ht
      have ht' := (convex_convexHull ℝ S).add_smul_sub_mem hp hu' ht
      simpa [obj] using (show sqNorm p ≤ sqNorm (mix p u t) from hmin ht')
    rw [show dot ((sqNorm p)⁻¹ • p) u = dot p u / sqNorm p by simp [dot, div_eq_inv_mul]; ring]
    exact (one_le_div hpos).mpr (by simpa [price, sqNorm] using hpu)
  · exact ⟨0, fun u hu hu0 ↦ (hs ⟨u, hu, hu0⟩).elim⟩

lemma Exposes.nonneg (hh : Exposes A h) (hx : x ∈ polygon A) : 0 ≤ dot h x := by
  have hc : Convex ℝ {a | 0 ≤ dot h a} := by
    intro p hp q hq s t hs ht _
    change 0 ≤ dot h (s • p + t • q)
    rw [show dot h (s • p + t • q) = s * dot h p + t * dot h q by simp [dot]; ring]
    exact add_nonneg (mul_nonneg hs hp) (mul_nonneg ht hq)
  refine convexHull_min (s := (A : Set Point)) ?_ hc hx
  intro a ha
  change 0 ≤ dot h a
  by_cases ha0 : a = 0
  · simp [ha0]
  · exact zero_le_one.trans (hh a ha ha0)

/-- The first-order condition follows from optimality on the polygon. -/
lemma linear_nonneg (he : (0 : Point) ∈ polygon A)
    (hm : ∀ z ∈ polygon A, obj b 0 ≤ obj b z) (hx : x ∈ polygon A) : 0 ≤ dot b x := by
  have hp : price b 0 0 ≤ price b 0 x :=
    variational fun t ht ↦ hm _ ((convex_convexHull ℝ (A : Set Point)).add_smul_sub_mem he hx ht)
  simpa [price] using hp

lemma obj_ge_sqNorm (hb : 0 ≤ dot b x) : sqNorm x ≤ obj b x := by
  unfold obj
  linarith

lemma obj_pos (hb : 0 ≤ dot b x) (hx : x ≠ 0) : 0 < obj b x :=
  (sqNorm_pos hx).trans_le (obj_ge_sqNorm hb)

lemma Step.support (hs : Step A b x u y) (hA : 0 ∈ A) (hy : y ≠ 0) (hb : 0 ≤ dot b y) :
    price b y u = price b y y := by
  obtain ⟨t, ht, he⟩ := hs.segment
  have hto : price b y y ≤ price b y u := by
    apply variational
    intro s hst
    have hm : mix y u s = mix x u (t + s * (1 - t)) := by
      rw [he]
      ext <;> simp [mix] <;> ring
    rw [hm]
    exact hs.best _ ⟨add_nonneg ht.1 (mul_nonneg hst.1 (sub_nonneg.mpr ht.2)),
      by nlinarith [mul_le_mul_of_nonneg_right hst.2 (sub_nonneg.mpr ht.2)]⟩
  have hfrom : price b y y ≤ price b y x := by
    apply variational
    intro s hst
    have hm : mix y x s = mix x u ((1 - s) * t) := by
      rw [he]
      ext <;> simp [mix] <;> ring
    rw [hm]
    exact hs.best _ ⟨mul_nonneg (sub_nonneg.mpr hst.2) ht.1,
      (mul_le_of_le_one_left ht.1 (sub_le_self _ hst.1)).trans ht.2⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, mix_zero] at he
      have hp := hs.nonpos hA
      rw [← he] at hp
      have hpos : 0 < price b y y := add_pos_of_pos_of_nonneg (sqNorm_pos hy) hb
      exact (hpos.not_ge (hto.trans hp)).elim
    · exact h
  have hcomb : price b y y = (1 - t) * price b y x + t * price b y u := by
    conv => lhs; arg 3; rw [he]
    simp only [price, dot_mix]
    ring
  symm
  apply hto.eq_or_lt.resolve_right
  intro hlt
  linarith only [hcomb, mul_lt_mul_of_pos_left hlt ht0,
    mul_le_mul_of_nonneg_left hfrom (sub_nonneg.mpr ht.2)]

/-- Finite geometric data used by the time bound. The scale `C` also controls
how close one must get to exclude atoms with strictly positive linear term. -/
structure Geometry (A : Finset Point) (b h : Point) (R C : ℝ) : Prop where
  zero_mem : 0 ∈ A
  exposes : Exposes A h
  linear : ∀ x ∈ polygon A, 0 ≤ dot b x
  radius : ∀ a ∈ A, obj b a ≤ R
  scale : sqNorm h ≤ C
  tilt : ∀ a ∈ A, 0 < dot b a → sqNorm a ≤ C * dot b a ^ 2

lemma exists_geometry (he : (0 : Point) ∈ (polygon A).extremePoints ℝ)
    (hm : ∀ z ∈ polygon A, obj b 0 ≤ obj b z) : ∃ h R C, Geometry A b h R C := by
  have h0 : 0 ∈ A := extremePoints_convexHull_subset he
  obtain ⟨h, hh⟩ := exists_exposer he
  obtain ⟨u, _, hu⟩ := A.exists_max_image (obj b) ⟨0, h0⟩
  let f := fun a ↦ sqNorm a / dot b a ^ 2
  obtain ⟨v, _, hv⟩ := A.exists_max_image f ⟨0, h0⟩
  refine ⟨h, obj b u, max (sqNorm h) (f v), h0, hh, fun _ hx ↦ ?_, hu, le_max_left .., ?_⟩
  · exact linear_nonneg (atom_mem h0) hm hx
  · intro a ha ha'
    exact (div_le_iff₀ (pow_pos ha' 2)).mp ((hv a ha).trans (le_max_right ..))

variable {R C : ℝ} {X U : ℕ → Point}

lemma Geometry.radius_nonneg (g : Geometry A b h R C) : 0 ≤ R := by
  simpa using g.radius 0 g.zero_mem

lemma Geometry.scale_nonneg (g : Geometry A b h R C) : 0 ≤ C :=
  (sqNorm_nonneg h).trans g.scale

lemma Step.trial (hs : Step A b x u y) (g : Geometry A b h R C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    obj b y ≤ (1 - t) * obj b x + t ^ 2 * R := by
  have hw := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hp := mul_nonpos_of_nonneg_of_nonpos hw (hs.nonpos g.zero_mem)
  have hq := mul_nonneg hw (sqNorm_nonneg x)
  have hr := mul_le_mul_of_nonneg_left (g.radius u hs.mem) (sq_nonneg t)
  have he : obj b (mix x u t) = (1 - t) * obj b x + t ^ 2 * obj b u +
      2 * (t * (1 - t)) * price b x u - t * (1 - t) * sqNorm x := by
    simp [obj, sqNorm, price, dot, mix]
    ring
  refine (hs.best t ht).trans ?_
  rw [he]
  linarith only [hp, hq, hr]

/-- A trajectory specifies exactly one atom at each step. -/
def Run (A : Finset Point) (b : Point) (X U : ℕ → Point) : Prop :=
  ∀ n, Step A b (X n) (U n) (X (n + 1))

/-- Nonemptiness of the set of infinite exact trajectories, by compact line search. -/
lemma exists_exact_run (hA : A.Nonempty) {f : Point → ℝ} (hf : Continuous f)
    (cost : Point → Point → ℝ) (x : Point) :
    ∃ X U : ℕ → Point, X 0 = x ∧ ∀ i, ExactStep A f cost (X i) (U i) (X (i + 1)) := by
  have hs : ∀ p, ∃ e : Point × Point, ExactStep A f cost p e.1 e.2 := by
    intro p
    obtain ⟨a, ha, horacle⟩ := A.exists_min_image (cost p) hA
    have hc : Continuous (mix p a) := continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨t, ht, hbest⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)) (hf.comp hc).continuousOn
    exact ⟨(a, mix p a t), ha, horacle, ⟨t, ht, rfl⟩, fun _ h ↦ hbest h⟩
  let e := fun p ↦ Classical.choose (hs p)
  let next := fun p ↦ (e p).2
  refine ⟨fun i ↦ next^[i] x, fun i ↦ (e (next^[i] x)).1, rfl, ?_⟩
  intro i
  change ExactStep A f cost (next^[i] x) (e (next^[i] x)).1 (next^[i.succ] x)
  rw [Function.iterate_succ_apply']
  exact Classical.choose_spec (hs (next^[i] x))

theorem exists_run (hA : A.Nonempty) (b x : Point) :
    ∃ X U : ℕ → Point, X 0 = x ∧ Run A b X U := by
  have hc : Continuous (obj b) := by
    unfold obj sqNorm dot
    fun_prop
  exact exists_exact_run hA hc (price b) x

lemma Run.feasible (run : Run A b X U) (hx : X 0 ∈ polygon A) (n : ℕ) :
    X n ∈ polygon A := by
  induction n with
  | zero => exact hx
  | succ n ih => exact (run n).feasible ih

lemma Run.antitone (run : Run A b X U) : Antitone (fun i ↦ obj b (X i)) :=
  antitone_nat_of_succ_le fun n ↦ (run n).descent

/-- The estimate starts from a full trial step and requires no bound on the initial gap. -/
lemma Run.rate (run : Run A b X U) (g : Geometry A b h R C) (k : ℕ) :
    k * obj b (X k) ≤ 4 * R := by
  have hR := g.radius_nonneg
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul]; positivity
  | succ k ih =>
    rw [Nat.cast_succ]
    rcases k.eq_zero_or_pos with hk | hk
    · subst k
      have ht := (run 0).trial g (t := 1) ⟨zero_le_one, le_rfl⟩
      norm_num at ht ⊢
      linarith
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : 0 < (k : ℝ) := by linarith
    have hk1 : 0 < (k : ℝ) + 1 := by linarith
    have hs : 2 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk1).mpr (by linarith)⟩
    have htr := (run k).trial g hs
    have ht : (k + 1 : ℝ) ^ 2 * obj b (X (k + 1)) ≤
        (k - 1 : ℝ) * (k + 1) * obj b (X k) + 4 * R := by
      refine (mul_le_mul_of_nonneg_left htr (sq_nonneg _)).trans_eq ?_
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left ht hk0.le
    have h2 := mul_le_mul_of_nonneg_left ih (mul_nonneg (sub_nonneg.mpr hk') hk1.le)
    apply le_of_mul_le_mul_left _ (mul_pos hk0 hk1)
    linarith only [h1, h2, hR]

lemma Run.small (run : Run A b X U) (g : Geometry A b h R C) {k : ℕ}
    (hk : 4 * R * C < (k : ℝ)) : obj b (X k) * C < 1 := by
  have h := (mul_le_mul_of_nonneg_right (run.rate g k) g.scale_nonneg).trans_lt hk
  have hk0 : 0 < (k : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) g.radius_nonneg) g.scale_nonneg) hk
  apply lt_of_mul_lt_mul_left _ hk0.le
  linarith only [h]

lemma dot_sq_le (x y : Point) : dot x y ^ 2 ≤ sqNorm x * sqNorm y := by
  have h : sqNorm x * sqNorm y = dot x y ^ 2 + det x y ^ 2 := by
    unfold sqNorm dot det
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma Geometry.near (g : Geometry A b h R C) (hx : x ∈ polygon A)
    (hs : obj b x * C < 1) : dot h x < 1 := by
  have ht : dot h x ^ 2 < 1 := calc
    _ ≤ sqNorm h * sqNorm x := dot_sq_le _ _
    _ ≤ C * obj b x := mul_le_mul g.scale (obj_ge_sqNorm (g.linear x hx))
      (sqNorm_nonneg x) g.scale_nonneg
    _ < 1 := by rwa [mul_comm]
  nlinarith [sq_nonneg (dot h x - 1)]

/-- In the small sublevel the oracle necessarily selects an atom in the supporting face. -/
lemma Step.on_face (p : Step A b x u y) (g : Geometry A b h R C) (hx : x ∈ polygon A)
    (hs : obj b x * C < 1) : dot b u = 0 := by
  have hbu := g.linear u (atom_mem p.mem)
  rcases hbu.eq_or_lt with he | hp
  · exact he.symm
  have hq := (mul_le_mul_of_nonneg_right (obj_ge_sqNorm (g.linear x hx))
    g.scale_nonneg).trans_lt hs
  have hlt : dot x u ^ 2 < dot b u ^ 2 := calc
    _ ≤ sqNorm x * sqNorm u := dot_sq_le _ _
    _ ≤ sqNorm x * (C * dot b u ^ 2) :=
      mul_le_mul_of_nonneg_left (g.tilt u p.mem hp) (sqNorm_nonneg x)
    _ < dot b u ^ 2 := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (pow_pos hp _) hq
  have hab := sq_lt_sq.mp hlt
  rw [abs_of_pos hp] at hab
  have hlo := (abs_lt.mp hab).1
  have hhi := p.nonpos g.zero_mem
  unfold price at hhi
  linarith

lemma det_product (x h u : Point) :
    det x h * det x u = sqNorm x * dot h u - dot h x * dot x u := by
  unfold sqNorm det dot
  ring

lemma det_cross (y h u v : Point) :
    det y h * det u v = dot y u * dot h v - dot y v * dot h u := by
  unfold det dot
  ring

lemma annihilator_zero (hbu : dot b u = 0) (hbv : dot b v = 0) (hd : det u v ≠ 0) :
    b = 0 := by
  apply Prod.ext
  · have he : b.1 * det u v = dot b u * v.2 - dot b v * u.2 := by unfold dot det; ring
    rw [hbu, hbv, zero_mul, zero_mul, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hd
  · have he : b.2 * det u v = dot b v * u.1 - dot b u * v.1 := by unfold dot det; ring
    rw [hbu, hbv, zero_mul, zero_mul, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hd

lemma same_sign {r s t : ℝ} (hrs : 0 < r * s) (hst : 0 < s * t) : 0 < r * t := by
  have hp : 0 < r * t * s ^ 2 := by linarith only [mul_pos hrs hst]
  exact pos_of_mul_pos_left hp (sq_nonneg _)

/-- Signed slope in a chart containing all nonzero atoms. -/
def slope (h : Point) (d : ℝ) (a : Point) : ℝ := d * det h a / dot h a

lemma slope_lt {d : ℝ} (hu : 1 ≤ dot h u) (hv : 1 ≤ dot h v) (hd : 0 < d * det u v) :
    slope h d u < slope h d v := by
  have hh : h ≠ 0 := by intro hz; norm_num [hz] at hu
  have he : d * det h v * dot h u - d * det h u * dot h v = sqNorm h * (d * det u v) := by
    unfold sqNorm det dot
    ring
  apply (div_lt_div_iff₀ (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv)).mpr
  exact sub_pos.mp (he.symm ▸ mul_pos (sqNorm_pos hh) hd)

lemma Step.nonpos_dot (p : Step A b x u y) (g : Geometry A b h R C) :
    dot x u ≤ 0 := by
  have hn := p.nonpos g.zero_mem
  unfold price at hn
  linarith [g.linear u (atom_mem p.mem)]

lemma Step.orientation (p : Step A b x u y) (g : Geometry A b h R C) (hx : x ∈ polygon A)
    (hx0 : x ≠ 0) (hu : u ≠ 0) : 0 < det x h * det x u := by
  rw [det_product]
  have hp : 0 < dot h u := zero_lt_one.trans_le (g.exposes u p.mem hu)
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (g.exposes.nonneg hx)
    (p.nonpos_dot g)).trans_lt (mul_pos (sqNorm_pos hx0) hp))

variable {z : Point}

/-- Two successive nonzero choices in the small sublevel span the plane.
Their annihilator `b` must vanish. -/
lemma Step.two_choices (p : Step A b x u y) (q : Step A b y v z) (g : Geometry A b h R C)
    (hx : x ∈ polygon A) (hs : obj b x * C < 1) (hy0 : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    b = 0 ∧ 0 < det y h * det u v ∧ 0 < det y u * det y h := by
  have hy := p.feasible hx
  have hs' := (mul_le_mul_of_nonneg_right p.descent g.scale_nonneg).trans_lt hs
  have hbu := p.on_face g hx hs
  have hbv := q.on_face g hy hs'
  have hby := g.linear y hy
  have hprice := p.support g.zero_mem hy0 hby
  unfold price at hprice
  rw [hbu, add_zero] at hprice
  have hu' := g.exposes u p.mem hu
  have hv' := g.exposes v q.mem hv
  have hpos : 0 < dot y u :=
    hprice.symm ▸ add_pos_of_pos_of_nonneg (sqNorm_pos hy0) hby
  have hdet : 0 < det y h * det u v := by
    rw [det_cross]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (q.nonpos_dot g)
      (zero_le_one.trans hu')).trans_lt (mul_pos hpos (zero_lt_one.trans_le hv')))
  have hb : b = 0 := annihilator_zero hbu hbv (right_ne_zero_of_mul hdet.ne')
  refine ⟨hb, hdet, ?_⟩
  rw [hb, zero_dot, add_zero] at hprice
  rw [mul_comm, det_product, hprice]
  change 0 < sqNorm y * dot h u - dot h y * sqNorm y
  rw [mul_comm (dot h y)]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left ((g.near hy hs').trans_le hu') (sqNorm_pos hy0))

/-- A nonzero output transmits the orientation from the old point to the new one. -/
lemma Step.transfer (p : Step A b x u y) (hh : dot h y < 1) (hu : 1 ≤ dot h u)
    {d : ℝ} (hd : 0 < d * det x u) : 0 < d * det y u := by
  obtain ⟨t, ht, he⟩ := p.segment
  have ht' : t < 1 := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, mix_one] at he
      exact (hh.not_ge (he.symm ▸ hu)).elim
    · exact h
  have hmul : d * det y u = (1 - t) * (d * det x u) := by
    rw [he]
    simp [det, mix]
    ring
  rw [hmul]
  exact mul_pos (sub_pos.mpr ht') hd

/-- A fixed sign can be propagated along the tail, with strictly increasing signed slopes. -/
lemma Step.turn (p : Step A b x u y) (q : Step A b y v z) (g : Geometry A b h R C)
    (hx : x ∈ polygon A) (hs : obj b x * C < 1) (hy0 : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {d : ℝ} (hd : 0 < d * det x u) :
    0 < d * det y v ∧ slope h d u < slope h d v := by
  obtain ⟨_, hcross, hdir⟩ := p.two_choices q g hx hs hy0 hu hv
  have hy := p.feasible hx
  have hs' := (mul_le_mul_of_nonneg_right p.descent g.scale_nonneg).trans_lt hs
  have hu' := g.exposes u p.mem hu
  have ho := same_sign (p.transfer (g.near hy hs') hu' hd) hdir
  exact ⟨same_sign ho (q.orientation g hy hy0 hv),
    slope_lt hu' (g.exposes v q.mem hv) (same_sign ho hcross)⟩

lemma Run.before (run : Run A b X U) (g : Geometry A b h R C) (hx : X 0 ∈ polygon A)
    {i j : ℕ} (hj : X j ≠ 0) (hi : i ≤ j) : X i ≠ 0 := by
  have hp := obj_pos (g.linear _ (run.feasible hx j)) hj
  have hd : obj b (X j) ≤ obj b (X i) := run.antitone hi
  intro hz
  rw [hz, obj_zero] at hd
  exact hp.not_ge hd

lemma Run.choice_ne_zero (run : Run A b X U) (g : Geometry A b h R C)
    (hx : X 0 ∈ polygon A) {i j : ℕ} (hj : X j ≠ 0) (hi : i < j) : U i ≠ 0 := by
  have hne := run.before g hx hj (show i + 1 ≤ j from hi)
  have hp := obj_pos (g.linear _ (run.feasible hx _)) hne
  have hd := (run i).best 1 ⟨zero_le_one, le_rfl⟩
  intro hz
  rw [mix_one, hz, obj_zero] at hd
  exact hp.not_ge hd

lemma count_slopes (h0 : 0 ∈ A) {N : ℕ} (s : Point → ℝ)
    (hu : ∀ i < N, U i ∈ A ∧ U i ≠ 0)
    (hs : ∀ i, i + 1 < N → s (U i) < s (U (i + 1))) : N < A.card := by
  classical
  have hmono : StrictMonoOn (fun i ↦ s (U i)) (Set.Iio N) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
    intro i _ _ hi
    exact hs i hi
  have hinj : Set.InjOn U (Finset.range N) := by
    intro i hi j hj he
    exact hmono.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (congrArg s he)
  have hsub : (Finset.range N).image U ⊂ A := by
    constructor
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (hu i (Finset.mem_range.mp hi)).1
    · intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (h h0)
      exact (hu i (Finset.mem_range.mp hi)).2 he
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_lt_card hsub

/-- In the small sublevel there are at most `A.card - 1` nonzero choices before the hit. -/
theorem Run.tail (run : Run A b X U) (g : Geometry A b h R C) (hx : X 0 ∈ polygon A)
    (hs : obj b (X 0) * C < 1) : X A.card = 0 := by
  by_contra hlast
  let d := det (X 0) h
  have hu := fun i (hi : i < A.card) ↦ run.choice_ne_zero g hx hlast hi
  have hnext : ∀ i, i + 1 < A.card → 0 < d * det (X i) (U i) →
      0 < d * det (X (i + 1)) (U (i + 1)) ∧ slope h d (U i) < slope h d (U (i + 1)) := by
    intro i hi hd
    have hd' : obj b (X i) ≤ obj b (X 0) := run.antitone (Nat.zero_le _)
    have hs' := (mul_le_mul_of_nonneg_right hd' g.scale_nonneg).trans_lt hs
    exact (run i).turn (run (i + 1)) g (run.feasible hx i) hs'
      (run.before g hx hlast hi.le) (hu i (Nat.lt_of_succ_lt hi)) (hu _ hi) hd
  have ho : ∀ i < A.card, 0 < d * det (X i) (U i) := by
    intro i hi
    induction i with
    | zero => exact (run 0).orientation g hx (run.before g hx hlast hi.le) (hu 0 hi)
    | succ i ih => exact (hnext i hi (ih (Nat.lt_of_succ_lt hi))).1
  apply (lt_irrefl A.card)
  exact count_slopes (U := U) g.zero_mem (slope h d) (fun i hi ↦ ⟨(run i).mem, hu i hi⟩)
    (fun i hi ↦ (hnext i hi (ho i (Nat.lt_of_succ_lt hi))).2)

/-- If the unconstrained minimizer differs from the origin, two further steps suffice. -/
theorem Run.tail_of_linear_ne_zero (run : Run A b X U) (g : Geometry A b h R C)
    (hx : X 0 ∈ polygon A) (hs : obj b (X 0) * C < 1) (hb : b ≠ 0) : X 2 = 0 := by
  by_contra hlast
  have hu := run.choice_ne_zero g hx hlast (show 0 < 2 by decide)
  have hv := run.choice_ne_zero g hx hlast (show 1 < 2 by decide)
  exact hb ((run 0).two_choices (run 1) g hx hs
    (run.before g hx hlast (show 1 ≤ 2 by decide)) hu hv).1

lemma Run.shift (run : Run A b X U) (W : ℕ) :
    Run A b (fun i ↦ X (W + i)) (fun i ↦ U (W + i)) := by
  intro i
  simpa only [Nat.add_assoc] using run (W + i)

/-- Explicit time bound, valid simultaneously for all starts and tie choices. -/
theorem Run.bound (run : Run A b X U) (g : Geometry A b h R C) (hx : X 0 ∈ polygon A)
    {W : ℕ} (hw : 4 * R * C < (W : ℝ)) {n : ℕ} (hn : W + A.card ≤ n) : X n = 0 := by
  have hz : X (W + A.card) = 0 :=
    (run.shift W).tail g (run.feasible hx W) (run.small g hw)
  by_contra hlast
  exact run.before g hx hlast hn hz

theorem Run.bound_of_linear_ne_zero (run : Run A b X U) (g : Geometry A b h R C)
    (hx : X 0 ∈ polygon A) (hb : b ≠ 0)
    {W : ℕ} (hw : 4 * R * C < (W : ℝ)) {n : ℕ} (hn : W + 2 ≤ n) : X n = 0 := by
  have hz : X (W + 2) = 0 :=
    (run.shift W).tail_of_linear_ne_zero g (run.feasible hx W) (run.small g hw) hb
  by_contra hlast
  exact run.before g hx hlast hn hz

/-- For each fixed planar polygon and quadratic with an optimal vertex at the origin,
one time works for every initial point and every minimizing-atom tie rule. -/
theorem uniform_hitting (he : (0 : Point) ∈ (polygon A).extremePoints ℝ)
    (hm : ∀ z ∈ polygon A, obj b 0 ≤ obj b z) :
    ∃ N : ℕ, ∀ X U : ℕ → Point, X 0 ∈ polygon A → Run A b X U → ∀ n ≥ N, X n = 0 := by
  obtain ⟨h, R, C, g⟩ := exists_geometry he hm
  obtain ⟨W, hw⟩ := exists_nat_gt (4 * R * C)
  exact ⟨W + A.card, fun _ _ hx run _ hn ↦ run.bound g hx hw hn⟩

/-- Squared Euclidean norm, including degenerate polygons. -/
theorem uniform_hitting_sqNorm (he : (0 : Point) ∈ (polygon A).extremePoints ℝ) :
    ∃ N : ℕ, ∀ X U : ℕ → Point, X 0 ∈ polygon A → Run A 0 X U → ∀ n ≥ N, X n = 0 := by
  apply uniform_hitting he
  intro z _
  simpa [obj, sqNorm] using sqNorm_nonneg z

/-! ## Arbitrary positive-definite quadratics and arbitrary optimal vertices -/

/-- Coefficients of a quadratic on the plane, with symmetric quadratic part. -/
structure Quadratic where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  linear : Point
  constant : ℝ

namespace Quadratic

def form (q : Quadratic) (x y : Point) : ℝ :=
  q.xx * x.1 * y.1 + q.xy * (x.1 * y.2 + x.2 * y.1) + q.yy * x.2 * y.2

def value (q : Quadratic) (x : Point) : ℝ := q.form x x + 2 * dot q.linear x + q.constant

/-- Pairing with half the gradient at `x` in the original coordinates. -/
def cost (q : Quadratic) (x a : Point) : ℝ := q.form x a + dot q.linear a

def PositiveDefinite (q : Quadratic) : Prop := ∀ x : Point, x ≠ 0 → 0 < q.form x x

/-- The entire dynamics is specified in the original coordinates. -/
def Run (q : Quadratic) (A : Finset Point) (X U : ℕ → Point) : Prop :=
  ∀ i, ExactStep A q.value q.cost (X i) (U i) (X (i + 1))

theorem exists_run (q : Quadratic) (hA : A.Nonempty) (x : Point) :
    ∃ X U : ℕ → Point, X 0 = x ∧ q.Run A X U := by
  have hc : Continuous q.value := by
    unfold value form dot
    fun_prop
  exact exists_exact_run hA hc q.cost x

variable {q : Quadratic} {p : Point}

/-- Triangular factorization of the positive-definite quadratic part. -/
private lemma factor (hq : q.PositiveDefinite) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < t ∧ r ^ 2 = q.xx ∧ r * s = q.xy ∧ s ^ 2 + t ^ 2 = q.yy := by
  have ha : 0 < q.xx := by
    simpa [form] using hq (1, 0) (by simp)
  have hd : 0 < q.xx * q.yy - q.xy ^ 2 := by
    have hv : (-q.xy, q.xx) ≠ (0 : Point) := by
      intro he
      exact ha.ne' (congrArg Prod.snd he)
    have hp := hq _ hv
    change 0 < q.xx * (-q.xy) * (-q.xy) +
      q.xy * ((-q.xy) * q.xx + q.xx * (-q.xy)) + q.yy * q.xx * q.xx at hp
    exact pos_of_mul_pos_right (by linarith only [hp] :
      0 < q.xx * (q.xx * q.yy - q.xy ^ 2)) ha.le
  let r := Real.sqrt q.xx
  let s := q.xy / r
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hrr : r ^ 2 = q.xx := Real.sq_sqrt ha.le
  have hrs : r * s = q.xy := mul_div_cancel₀ _ hr.ne'
  have hc : 0 < q.yy - s ^ 2 := by
    apply pos_of_mul_pos_right _ ha.le
    rw [← hrr, ← hrs] at hd
    rw [← hrr]
    linarith only [hd]
  refine ⟨r, s, Real.sqrt (q.yy - s ^ 2), hr, Real.sqrt_pos.mpr hc, hrr, hrs, ?_⟩
  rw [Real.sq_sqrt hc.le]
  ring

/-- Affine coordinates preserving objective differences and all oracle comparisons. -/
private structure Coordinates (q : Quadratic) (p : Point) where
  F : Point →ᵃ[ℝ] Point
  b : Point
  inj : Function.Injective F
  center : F p = 0
  values : ∀ x, obj b (F x) = q.value x - q.value p
  costs : ∀ x a, price b (F x) (F a) = q.cost x a - q.cost x p

private lemma coordinates (hq : q.PositiveDefinite) (p : Point) : Nonempty (Coordinates q p) := by
  obtain ⟨r, s, t, hr, ht, hrr, hrs, hst⟩ := factor hq
  let L : Point →ₗ[ℝ] Point := {
    toFun := fun x ↦ (r * x.1 + s * x.2, t * x.2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro a x; ext <;> simp <;> ring
  }
  let F : Point →ᵃ[ℝ] Point := {
    toFun := fun x ↦ L (x - p)
    linear := L
    map_vadd' := by
      intro x y
      simp only [vadd_eq_add, add_sub_assoc, map_add]
  }
  have hinj : Function.Injective F := by
    intro x y he
    change L (x - p) = L (y - p) at he
    have h₂ := congrArg Prod.snd he
    have h₁ := congrArg Prod.fst he
    change t * (x.2 - p.2) = t * (y.2 - p.2) at h₂
    change r * (x.1 - p.1) + s * (x.2 - p.2) = r * (y.1 - p.1) + s * (y.2 - p.2) at h₁
    have h₂' := mul_left_cancel₀ ht.ne' h₂
    rw [h₂'] at h₁
    have h₁' := mul_left_cancel₀ hr.ne' (add_right_cancel h₁)
    exact Prod.ext (sub_left_inj.mp h₁') (sub_left_inj.mp h₂')
  have hform (x y : Point) : dot (L x) (L y) = q.form x y := calc
    _ = r ^ 2 * x.1 * y.1 + (r * s) * (x.1 * y.2 + x.2 * y.1) +
        (s ^ 2 + t ^ 2) * x.2 * y.2 := by simp [dot, L]; ring
    _ = _ := by rw [hrr, hrs, hst]; rfl
  let g₁ := q.xx * p.1 + q.xy * p.2 + q.linear.1
  let g₂ := q.xy * p.1 + q.yy * p.2 + q.linear.2
  let b₁ := g₁ / r
  let b₂ := (g₂ - b₁ * s) / t
  have hb₁ : b₁ * r = g₁ := div_mul_cancel₀ _ hr.ne'
  have hb₂ : b₁ * s + b₂ * t = g₂ := by
    dsimp only [b₂]
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have hlin (x : Point) : dot (b₁, b₂) (L x) = q.cost p x := calc
    _ = b₁ * r * x.1 + (b₁ * s + b₂ * t) * x.2 := by simp [L, dot]; ring
    _ = _ := by rw [hb₁, hb₂]; unfold g₁ g₂ cost form dot; ring
  refine ⟨F, (b₁, b₂), hinj, ?_, ?_, ?_⟩
  · change L (p - p) = 0
    simp
  · intro x
    change dot (L (x - p)) (L (x - p)) + 2 * dot (b₁, b₂) (L (x - p)) = _
    rw [hform, hlin]
    simp [value, cost, form, dot]
    ring
  · intro x a
    change dot (L (x - p)) (L (a - p)) + dot (b₁, b₂) (L (a - p)) = _
    rw [hform, hlin]
    simp [cost, form, dot]
    ring

private lemma Coordinates.mix_map (e : Coordinates q p) (x a : Point) (t : ℝ) :
    e.F (mix x a t) = mix (e.F x) (e.F a) t := by
  have h := e.F.map_vadd x (t • (a -ᵥ x))
  rw [map_smul, e.F.linearMap_vsub] at h
  simpa only [vadd_eq_add, vsub_eq_sub, add_comm, mix] using h

private lemma Coordinates.polygon_image (e : Coordinates q p) (A : Finset Point) :
    polygon (A.image e.F) = e.F '' polygon A := by
  unfold polygon
  rw [Finset.coe_image, AffineMap.image_convexHull]

private lemma Coordinates.extreme (e : Coordinates q p)
    (he : p ∈ (polygon A).extremePoints ℝ) :
    (0 : Point) ∈ (polygon (A.image e.F)).extremePoints ℝ := by
  have hc : Convex ℝ (polygon A) := convex_convexHull ℝ _
  obtain ⟨hp, hs⟩ := hc.mem_extremePoints_iff_convex_sdiff.mp he
  rw [e.polygon_image, ← e.center]
  apply (hc.affine_image e.F).mem_extremePoints_iff_convex_sdiff.mpr
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rw [← Set.image_singleton, ← Set.image_sdiff e.inj]
  exact hs.affine_image e.F

private lemma Coordinates.step (e : Coordinates q p) (hs : ExactStep A q.value q.cost x u y) :
    PlanarFW.Step (A.image e.F) e.b (e.F x) (e.F u) (e.F y) := by
  refine ⟨Finset.mem_image_of_mem _ hs.mem, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
    rw [e.costs, e.costs]
    exact sub_le_sub (hs.oracle w hw) le_rfl
  · obtain ⟨t, ht, rfl⟩ := hs.segment
    exact ⟨t, ht, e.mix_map x u t⟩
  · intro t ht
    rw [← e.mix_map, e.values, e.values]
    exact sub_le_sub (hs.best t ht) le_rfl

/-- A single time bound for a fixed positive-definite planar quadratic and polygon.
The starting point can be any point of the polygon, and ties can be resolved anew
at every step. Both the objective and the oracle use the original coordinates. -/
theorem uniform_hitting (hq : q.PositiveDefinite) (he : p ∈ (polygon A).extremePoints ℝ)
    (hm : ∀ z ∈ polygon A, q.value p ≤ q.value z) :
    ∃ N : ℕ, ∀ X U : ℕ → Point, X 0 ∈ polygon A → q.Run A X U → ∀ n ≥ N, X n = p := by
  obtain ⟨e⟩ := coordinates hq p
  have hm' : ∀ z ∈ polygon (A.image e.F), obj e.b 0 ≤ obj e.b z := by
    rw [e.polygon_image]
    rintro _ ⟨z, hz, rfl⟩
    rw [obj_zero, e.values]
    exact sub_nonneg.mpr (hm z hz)
  obtain ⟨N, hN⟩ := PlanarFW.uniform_hitting (e.extreme he) hm'
  refine ⟨N, ?_⟩
  intro X U hx run n hn
  have hx' : e.F (X 0) ∈ polygon (A.image e.F) := by
    rw [e.polygon_image]
    exact ⟨X 0, hx, rfl⟩
  have hrun : PlanarFW.Run (A.image e.F) e.b (e.F ∘ X) (e.F ∘ U) :=
    fun i ↦ e.step (run i)
  exact e.inj ((hN _ _ hx' hrun n hn).trans e.center.symm)

end Quadratic

end PlanarFW
