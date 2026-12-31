import Analysis
import Plane

/-!
# The planar finite horizon at an extreme optimum for a smooth convex objective

The objective need not be quadratic or strongly convex. Coordinates translate the
minimizer to zero. All line-search comparisons refer to the whole closed segment.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PlanarFW.Smooth

variable {A : Finset Point} {h : Point}
  {f : Point → ℝ} {G : Point → Point →ₗ[ℝ] ℝ}
  {x v : ℕ → Point} {t : ℕ → ℝ} {L D : ℝ}

private def dual (g : Point →ₗ[ℝ] ℝ) : Point := (g (1,0), g (0,1))

private lemma repr_dot (g : Point →ₗ[ℝ] ℝ) (y : Point) : dot (dual g) y = g y := by
  have e : y.1 • ((1,0):Point) + y.2 • ((0,1):Point) = y := by ext <;> simp
  calc
    _ = g (y.1 • ((1,0):Point) + y.2 • ((0,1):Point)) := by
      simp only [dual,dot,map_add,map_smul,smul_eq_mul]
      ring
    _ = _ := congrArg g e

private lemma price_pos (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (R : FW.Run (A:Set Point) f G x v t) {i : ℕ} (hx : x i ≠ 0) :
    0 < G (x i) (x i) := by
  have pos := (P.optimal _ (R.feasible i)).lt_of_ne fun h ↦ hx (uniq _ (R.feasible i) h.symm)
  have h := P.lower _ (R.feasible i) _ P.feasible
  rw [zero_sub,map_neg] at h
  linarith

private lemma price_low (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (R : FW.Run (A:Set Point) f G x v t) (i : ℕ) : G (x i) (v i) ≤ 0 := by
  simpa only [map_zero] using R.oracle i 0 P.atom

private lemma output_stationary (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (R : FW.Run (A:Set Point) f G x v t) {i : ℕ} (hy : x (i+1) ≠ 0) :
    G (x (i+1)) (v i) = G (x (i+1)) (x (i+1)) := by
  let S := segment ℝ (x i) (v i)
  have sub : S ⊆ polygon A :=
    (convex_convexHull ℝ (A:Set Point)).segment_subset (R.feasible i) (R.atom_mem i)
  have seg : x (i+1) ∈ S := by
    rw [show S = _ from segment_eq_image ℝ (x i) (v i)]
    exact ⟨t i,R.fraction i,(R.step i).symm⟩
  have inner : FW.Problem S f G (x (i+1)) 0 L D := by
    refine ⟨seg,le_rfl,P.mu_le,P.smooth_pos,P.diam_pos,?_,?_,?_,?_⟩
    · rw [(convex_segment _ _).convexHull_eq]
      exact fun _ hp _ hq ↦ P.diam _ (sub hp) _ (sub hq)
    · rw [(convex_segment _ _).convexHull_eq]
      intro z hz
      rw [segment_eq_image] at hz
      obtain ⟨s,h,rfl⟩ := hz
      exact R.search i s h
    · rw [(convex_segment _ _).convexHull_eq]
      exact fun _ hp _ hq ↦ P.lower _ (sub hp) _ (sub hq)
    · rw [(convex_segment _ _).convexHull_eq]
      exact fun _ hp _ hq ↦ P.upper _ (sub hp) _ (sub hq)
  let g := G (x (i+1))
  have h₁ : 0 ≤ g (v i - x (i+1)) :=
    inner.stationary (subset_convexHull ℝ _ (right_mem_segment ℝ (x i) (v i)))
  have h₂ : 0 ≤ g (x i - x (i+1)) :=
    inner.stationary (subset_convexHull ℝ _ (left_mem_segment ℝ (x i) (v i)))
  rw [map_sub] at h₁ h₂
  have ht : 0 < t i := by
    refine (R.fraction i).1.lt_of_ne ?_
    intro e
    have eq : x (i+1) = x i := by simpa only [← e,sub_zero,one_smul,zero_smul,add_zero] using R.step i
    have pos := price_pos P uniq R hy
    unfold g at h₁
    rw [eq] at h₁ pos
    linarith only [pos,h₁,price_low P R i]
  have heq := congrArg g (R.step i)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at heq
  change g (v i) = g (x (i+1))
  refine le_antisymm ?_ (sub_nonneg.mp h₁)
  apply le_of_mul_le_mul_left _ ht
  linarith only [heq,mul_nonneg (sub_nonneg.mpr (R.fraction i).2) h₂]

private lemma orientation (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (R : FW.Run (A:Set Point) f G x v t) (ex : Exposes A h)
    {i : ℕ} (hx : x i ≠ 0) (hu : v i ≠ 0) :
    0 < det (dual (G (x i))) h * det (x i) (v i) := by
  rw [det_cross, repr_dot, repr_dot]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (price_low P R i)
    (ex.nonneg (R.feasible i))).trans_lt
      (mul_pos (price_pos P uniq R hx) (zero_lt_one.trans_le (ex _ (R.atom i) hu))))

private lemma turn (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (R : FW.Run (A:Set Point) f G x v t) (ex : Exposes A h)
    {i : ℕ} (hy : x (i+1) ≠ 0) (hu : v i ≠ 0) (hv : v (i+1) ≠ 0)
    (small : dot h (x (i+1)) < 1) {d : ℝ} (hd : 0 < d * det (x i) (v i)) :
    0 < d * det (x (i+1)) (v (i+1)) ∧ slope h d (v i) < slope h d (v (i+1)) := by
  have pu := ex _ (R.atom i) hu
  have pv := ex _ (R.atom (i+1)) hv
  have ht : t i < 1 := by
    refine (R.fraction i).2.lt_of_ne ?_
    intro e
    have eq : x (i+1) = v i := by simpa only [e,sub_self,zero_smul,one_smul,zero_add] using R.step i
    rw [eq] at small
    exact small.not_ge pu
  have push : 0 < d * det (x (i+1)) (v i) := by
    have e : d * det (x (i+1)) (v i) = (1-t i) * (d * det (x i) (v i)) := by
      rw [R.step i]
      simp [det]
      ring
    rw [e]
    exact mul_pos (sub_pos.mpr ht) hd
  have eq := output_stationary P uniq R hy
  have py := price_pos P uniq R hy
  have orient : 0 < det (x (i+1)) (v i) * det (dual (G (x (i+1)))) h := by
    rw [mul_comm,det_cross,repr_dot,repr_dot,eq]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (small.trans_le pu) py)
  have cross : 0 < det (dual (G (x (i+1)))) h * det (v i) (v (i+1)) := by
    rw [det_cross,repr_dot,repr_dot,eq]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (price_low P R (i+1))
      (zero_le_one.trans pu)).trans_lt (mul_pos py (zero_lt_one.trans_le pv)))
  have sign := same_sign push orient
  exact ⟨same_sign sign (orientation P uniq R ex hy hv),
    slope_lt pu pv (same_sign sign cross)⟩

/-- Once all subsequent points are in the indicated open strip, slopes
of nonzero choices must be strictly ordered until the first hit. -/
theorem strip_bound (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (R : FW.Run (A:Set Point) f G x v t) (ex : Exposes A h)
    {W : ℕ} (small : ∀ i ≥ W, dot h (x i) < 1) : x (W+A.card) = 0 := by
  by_contra last
  let d := det (dual (G (x W))) h
  have hn : ∀ i ≤ A.card, x (W+i) ≠ 0 :=
    fun i hi e ↦ last (P.stays R uniq (Nat.add_le_add_left hi W) e)
  have hv : ∀ i < A.card, v (W+i) ≠ 0 :=
    fun i hi e ↦ hn (i+1) hi (P.hit_of_atom R uniq (i := W+i) e)
  have step : ∀ i, i+1 < A.card → 0 < d * det (x (W+i)) (v (W+i)) →
      0 < d * det (x (W+(i+1))) (v (W+(i+1))) ∧
        slope h d (v (W+i)) < slope h d (v (W+(i+1))) := by
    intro i hi hd
    exact turn P uniq R ex (i := W+i) (hn (i+1) hi.le) (hv i (by omega)) (hv (i+1) hi)
      (small _ (by omega)) hd
  have walk : ∀ i < A.card, 0 < d * det (x (W+i)) (v (W+i)) := by
    intro i hi
    induction i with
    | zero => exact orientation P uniq R ex (hn 0 hi.le) (hv 0 hi)
    | succ i ih => exact (step i hi (ih (by omega))).1
  apply lt_irrefl A.card
  exact count_slopes (U := fun i ↦ v (W+i)) P.atom (slope h d)
    (fun i hi ↦ ⟨R.atom _, hv i hi⟩) (fun i hi ↦ (step i hi (walk i (by omega))).2)

private lemma strip_entry (P : FW.Problem (A:Set Point) f G 0 0 L D)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0) (ct : ContinuousOn f (polygon A))
    (h : Point) :
    ∃ W : ℕ, ∀ (x v : ℕ → Point) (t : ℕ → ℝ), FW.Run (A:Set Point) f G x v t →
      ∀ i ≥ W, dot h (x i) < 1 := by
  let F := {y | 1 ≤ dot h y}
  have closed : IsClosed F := by
    have hc : Continuous (dot h) := by unfold dot; fun_prop
    exact isClosed_le continuous_const hc
  by_cases ne : (polygon A ∩ F).Nonempty
  · have compact : IsCompact (polygon A) := A.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨y,hy,low⟩ := (compact.inter_right closed).exists_isMinOn ne
      (ct.mono Set.inter_subset_left)
    have pos : 0 < f y - f 0 := by
      apply sub_pos.mpr
      refine (P.optimal _ hy.1).lt_of_ne ?_
      intro eq
      have hy0 := uniq _ hy.1 eq.symm
      have ge : 1 ≤ dot h y := hy.2
      rw [hy0, dot_zero] at ge
      exact zero_lt_one.not_ge ge
    obtain ⟨W,hW⟩ := exists_nat_gt (2*(L*D^2)/(f y-f 0))
    refine ⟨W+1,?_⟩
    intro x v t R i hi
    by_contra! ge
    have lb : f y ≤ f (x i) := low ⟨R.feasible i,ge⟩
    have ub := P.energy_le R (i := i) (by omega)
    have strict : 2*(L*D^2)/((i:ℝ)+2) < f y-f 0 := by
      rw [div_lt_iff₀ (by positivity)]
      have lt : (W:ℝ) < i := by exact_mod_cast (show W < i from hi)
      linarith only [(div_lt_iff₀ pos).mp (hW.trans lt),pos]
    linarith only [strict,ub,lb]
  · refine ⟨0,?_⟩
    intro x v t R i _
    exact lt_of_not_ge fun ge ↦ ne ⟨x i,R.feasible i,ge⟩

/-- Uniform termination on a polygon for any smooth convex objective
with a unique minimizer at the vertex zero. -/
theorem uniform_hitting {g : Point → Point →L[ℝ] ℝ}
    (he : (0:Point) ∈ (polygon A).extremePoints ℝ)
    (opt : IsMinOn f (polygon A) 0)
    (uniq : ∀ z ∈ polygon A, f z = f 0 → z = 0)
    (df : ∀ z ∈ polygon A, HasFDerivWithinAt f (g z) (polygon A) z)
    (lip : ∀ z ∈ polygon A, ∀ y ∈ polygon A, ‖g y - g z‖ ≤ L * ‖y-z‖)
    (hL : 0 < L) (cv : ConvexOn ℝ (polygon A) f) :
    ∃ W : ℕ, ∀ (x v : ℕ → Point) (t : ℕ → ℝ),
      FW.Run (A:Set Point) f (fun y ↦ (g y).toLinearMap) x v t → x (W+A.card) = 0 := by
  obtain ⟨D,hD,diam⟩ := FW.finite_diameter A.finite_toSet
  obtain ⟨h,ex⟩ := exists_exposer he
  have P := FW.problem_of_smooth he opt df lip (strongConvexOn_zero.mpr cv)
    le_rfl hL.le hL hD diam
  have ct : ContinuousOn f (polygon A) := fun y hy ↦ (df y hy).continuousWithinAt
  obtain ⟨W,small⟩ := strip_entry P uniq ct h
  exact ⟨W,fun _ _ _ R ↦ strip_bound P uniq R ex (small _ _ _ R)⟩

end PlanarFW.Smooth
end
