import Vertex
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Classical hypotheses for Frank–Wolfe termination

The derivative is required only relative to the feasible set. The time constant is chosen
before the start, the linear minimizers and the exact line searches. No choice of exposing
functional is requested from the user of the finite-hull theorems.
-/

set_option autoImplicit false

open Set

namespace FW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A P : Set E} {c : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ} {μ L D : ℝ}

/-- An optimal vertex exposes itself independently of the objective function. -/
theorem exposes_of_extreme (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (hD : 0 < D) : ∃ h H, Exposes A c h D H := by
  have out : c ∉ convexHull ℝ (A \ {c}) := by
    have hp := ((convex_convexHull ℝ A).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hc).2
    have hs : A \ {c} ⊆ convexHull ℝ A \ {c} :=
      fun _ hm ↦ ⟨subset_convexHull ℝ A hm.1, hm.2⟩
    exact fun hc' ↦ hp (convexHull_mono hs hc')
  obtain ⟨l, b, hb, hall⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((fin.sdiff.isCompact_convexHull ℝ).isClosed) out
  have hd : 0 < b - l c := sub_pos.mpr hb
  let u : E →L[ℝ] ℝ := (b - l c)⁻¹ • l
  refine ⟨u.toLinearMap, max (1 / D) ‖u‖, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < 1 / D) (le_max_left _ _)
  · rw [mul_comm]
    exact (div_le_iff₀ hD).mp (le_max_left _ _)
  · intro x
    change |u x| ≤ _
    rw [← Real.norm_eq_abs]
    exact (u.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro v hv hn
    have hh := hall v (subset_convexHull ℝ _ ⟨hv, hn⟩)
    change 1 ≤ u (v - c)
    change 1 ≤ (b - l c)⁻¹ * l (v - c)
    rw [map_sub]
    rw [← div_eq_inv_mul]
    exact (one_le_div hd).mpr (sub_le_sub_right hh.le _)

/-- The descent lemma along a feasible segment. -/
theorem smooth_upper (hp : Convex ℝ P)
    (df : ∀ x ∈ P, HasFDerivWithinAt f (g x) P x)
    (lip : ∀ x ∈ P, ∀ y ∈ P, ‖g y - g x‖ ≤ L * ‖y - x‖)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    f y ≤ f x + g x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x
  let z (t : ℝ) := x + t • d
  have hz : MapsTo z (Icc (0 : ℝ) 1) P := fun _ ht ↦ hp.add_smul_sub_mem hx hy ht
  let a := L / 2 * ‖d‖ ^ 2
  let F (t : ℝ) := f (z t) - t * g x d - t * t * a
  let G (t : ℝ) := g (z t) d - g x d - (t + t) * a
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (G t) (Icc (0 : ℝ) 1) t := by
    have idt := hasDerivAt_id' t
    have dz : HasDerivAt z d t := by
      simpa only [one_smul] using (idt.smul_const d).const_add x
    have h := (df _ (hz ht)).comp_hasDerivWithinAt t dz.hasDerivWithinAt hz
    have h₂ : HasDerivAt (fun s : ℝ ↦ s * s * a) ((t + t) * a) t := by
      have hh := (idt.mul idt).mul_const a
      rw [one_mul, mul_one] at hh
      exact hh
    exact (h.sub (hasDerivAt_mul_const (g x d)).hasDerivWithinAt).sub h₂.hasDerivWithinAt
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G t ≤ 0 := by
    have b := ((g (z t) - g x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (lip x hx _ (hz ht)) (norm_nonneg _))
    have eq : z t - x = t • d := add_sub_cancel_left _ _
    rw [eq, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      sub_apply] at b
    dsimp only [G, a]
    linarith only [(le_abs_self _).trans b]
  have anti : AntitoneOn F (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hn t (interior_subset ht))
  have h := anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F, z, a, d, one_smul, zero_smul, add_zero, add_sub_cancel, one_mul, zero_mul,
    sub_zero] at h
  linarith only [h]

/-- Pass from the Jensen inequality on a whole segment to the supporting inequality at
one endpoint. The opposite smooth estimate controls the remainder there. -/
theorem strong_lower (sc : StrongConvexOn P μ f) (hμ : 0 ≤ μ) (hL : 0 < L)
    (df : ∀ x ∈ P, HasFDerivWithinAt f (g x) P x)
    (lip : ∀ x ∈ P, ∀ y ∈ P, ‖g y - g x‖ ≤ L * ‖y - x‖)
    {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    f x + g x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have negdf : ∀ u ∈ P, HasFDerivWithinAt (-f) ((-g) u) P u :=
    fun u hu ↦ (df u hu).neg
  have neglip : ∀ u ∈ P, ∀ v ∈ P, ‖(-g) v - (-g) u‖ ≤ L * ‖v - u‖ := by
    intro u hu v hv
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact lip u hu v hv
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, hs, hb⟩ := exists_pos_mul_lt hε ((L + μ) / 2 * ‖y - x‖ ^ 2)
  let t := min s 1
  have ht : 0 < t := lt_min hs zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have bd := (mul_le_mul_of_nonneg_left (show t ≤ s from min_le_left _ _)
    (by positivity : 0 ≤ (L + μ) / 2 * ‖y - x‖ ^ 2)).trans hb.le
  let z := x + t • (y - x)
  have hz : z ∈ P := sc.1.add_smul_sub_mem hx hy ⟨ht.le, ht'⟩
  have lo := smooth_upper sc.1 negdf neglip hx hz
  have hz' : z - x = t • (y - x) := add_sub_cancel_left _ _
  simp only [Pi.neg_apply, hz', neg_apply, map_smul, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at lo
  have hi := sc.2 hx hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  have eq : (1 - t) • x + t • y = z := by
    dsimp only [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [eq, norm_sub_rev] at hi
  simp only [smul_eq_mul] at hi
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [lo, hi, mul_le_mul_of_nonneg_left bd ht.le]

/-- The family of runs is nonempty from every feasible initial point, also at ties. -/
theorem exists_run {G : E → E →ₗ[ℝ] ℝ} (fin : A.Finite)
    (hc : ContinuousOn f (convexHull ℝ A))
    {a : E} (ha : a ∈ convexHull ℝ A) :
    ∃ x v t, Run A f G x v t ∧ x 0 = a := by
  classical
  have ne : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, convexHull_empty] at ha
    exact ha
  let S := convexHull ℝ A
  let seg (y b : E) (s : ℝ) := (1 - s) • y + s • b
  have step (y : S) : ∃ b : E, ∃ r : ℝ, b ∈ A ∧ (∀ w ∈ A, G y b ≤ G y w) ∧
      r ∈ Icc (0 : ℝ) 1 ∧ seg y b r ∈ S ∧
      ∀ s ∈ Icc (0 : ℝ) 1, f (seg y b r) ≤ f (seg y b s) := by
    obtain ⟨b, hb, hor⟩ := fin.toFinset.exists_min_image (G y)
      (by simpa using ne : fin.toFinset.Nonempty)
    simp only [Set.Finite.mem_toFinset] at hb hor
    have into : MapsTo (seg y b) (Icc 0 1) S := fun s hs ↦
      convex_convexHull ℝ A y.property (subset_convexHull ℝ A hb)
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hseg : Continuous (seg y b) :=
      ((continuous_const.sub continuous_id').smul continuous_const).add
        (continuous_id'.smul continuous_const)
    obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (hc.comp hseg.continuousOn into)
    exact ⟨b, r, hb, hor, hr, into hr, fun _ hs ↦ hmin hs⟩
  choose b t ht using step
  let z : ℕ → S := Nat.rec (motive := fun _ ↦ S) ⟨a, ha⟩
    fun _ y ↦ ⟨seg y (b y) (t y), (ht y).2.2.2.1⟩
  refine ⟨fun i ↦ (z i).val, fun i ↦ b (z i), fun i ↦ t (z i), ?_, rfl⟩
  exact ⟨ha, fun i ↦ (ht (z i)).1, fun i ↦ (ht (z i)).2.1, fun i ↦ (ht (z i)).2.2.1,
    fun _ ↦ rfl, fun i ↦ (ht (z i)).2.2.2.2⟩

/-- First-order form of the two curvature assumptions for a derivative on the hull. -/
theorem problem_of_smooth (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (sc : StrongConvexOn (convexHull ℝ A) μ f)
    (hμ : 0 ≤ μ) (hm : μ ≤ L) (hL : 0 < L) (hD : 0 < D)
    (diam : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖y - x‖ ≤ D) :
    Problem A f (fun x ↦ (g x).toLinearMap) c μ L D :=
  ⟨extremePoints_convexHull_subset hc, hμ, hm, hL, hD, diam, fun _ hx ↦ opt hx,
    fun _ hx _ hy ↦ strong_lower sc hμ hL df lip hx hy,
    fun _ hx _ hy ↦ smooth_upper sc.1 df lip hx hy⟩

/-- A single positive diameter bound for all starting points. -/
theorem finite_diameter (fin : A.Finite) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖y - x‖ ≤ D := by
  obtain ⟨D, h⟩ := Metric.isBounded_iff.mp (fin.isCompact_convexHull ℝ).isBounded
  exact ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _),
    fun x hx y hy ↦ by rw [← dist_eq_norm]; exact (h hy hx).trans (le_max_right _ _)⟩

/-- Smooth convex minimization on a polytope. Uniqueness at a vertex suffices for exact
termination from every feasible start for every legal sequence of vertex choices. -/
theorem polytope_finite (fin : A.Finite) (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (uniq : ∀ z ∈ convexHull ℝ A, f z = f c → z = c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (hL : 0 < L) (cv : ConvexOn ℝ (convexHull ℝ A) f)
    {x v : ℕ → E} {t : ℕ → ℝ} (R : Run A f (fun z ↦ (g z).toLinearMap) x v t) :
    ∃ T, FirstHit x c T := by
  obtain ⟨D, hD, diam⟩ := finite_diameter fin
  obtain ⟨h, H, S⟩ := exposes_of_extreme fin hc hD
  have prob := problem_of_smooth hc opt df lip (strongConvexOn_zero.mpr cv)
    le_rfl hL.le hL hD diam
  exact finite_hit prob S R (fin.isCompact_convexHull ℝ)
    (fun y hy ↦ (df y hy).continuousWithinAt) uniq

/-- A fixed geometry and smoothness determine the constants before the starting point.
The last conjunct is an absolute error estimate uniform in that point and all tie choices. -/
theorem polytope_logarithmic (fin : A.Finite)
    (hc : c ∈ (convexHull ℝ A).extremePoints ℝ)
    (opt : IsMinOn f (convexHull ℝ A) c)
    (df : ∀ x ∈ convexHull ℝ A, HasFDerivWithinAt f (g x) (convexHull ℝ A) x)
    (lip : ∀ x ∈ convexHull ℝ A, ∀ y ∈ convexHull ℝ A, ‖g y - g x‖ ≤ L * ‖y - x‖)
    (sc : StrongConvexOn (convexHull ℝ A) μ f) (hμ : 0 < μ) (hm : μ ≤ L) :
    ∃ D H C q : ℝ, 0 < D ∧ 0 < H ∧ 1 ≤ D * H ∧ 0 < C ∧ 0 < q ∧ q < 1 ∧
      (∀ a ∈ convexHull ℝ A, ∃ x v t,
        Run A f (fun z ↦ (g z).toLinearMap) x v t ∧ x 0 = a) ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f (fun z ↦ (g z).toLinearMap) x v t →
        (∃ T, FirstHit x c T ∧ (x 0 ≠ c → (T : ℝ) ≤ timeBound μ L D H ‖x 0 - c‖)) ∧
        ∀ i, f (x i) - f c ≤ C * q ^ i := by
  obtain ⟨D, hD, diam⟩ := finite_diameter fin
  obtain ⟨h, H, S⟩ := exposes_of_extreme fin hc hD
  have prob := problem_of_smooth hc opt df lip sc hμ.le hm (hμ.trans_le hm) hD diam
  obtain ⟨C, q, hC, hq, hq', err⟩ := absolute_geometric prob S hμ (norm_nonneg (g c))
    (fun z ↦ by rw [← Real.norm_eq_abs]; exact (g c).le_opNorm z)
  refine ⟨D, H, C, q, hD, S.pos, S.scale, hC, hq, hq', ?_, ?_⟩
  · exact fun _ ha ↦ exists_run fin (fun y hy ↦ (df y hy).continuousWithinAt) ha
  intro x v t R
  obtain ⟨T, hit⟩ := strong_finite_hit prob S R hμ
  exact ⟨⟨T, hit, fun hn ↦ logarithmic_bound prob S R hμ hn hit⟩, err x v t R⟩

end FW
