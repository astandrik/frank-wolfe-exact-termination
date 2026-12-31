import ExactTime

/-!
# An explicit penultimate gap from two vertices of the supporting face

All first hits considered in this file are for the squared norm. No common vertex norm
is assumed. The usual line-search objective is compared to every point of the segment.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace FW.Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} {c : E} {D : ℝ} {x v : ℕ → E} {t : ℕ → ℝ}

/-- Vertices attaining equality in the supporting inequality at c. -/
def tightAtoms (A : Set E) (c : E) : Set E := {a ∈ A | ⟪c, a⟫ = objective c}

/-- Admissible ordered pairs, before testing dynamical reachability. -/
def tightPairs (A : Set E) (c : E) : Set (E × E) :=
  {p ∈ tightAtoms A c ×ˢ tightAtoms A c | ⟪p.1, p.2⟫ < objective c}

/-- The two scalars attached to the pair (penultimate atom, last atom). -/
def deficit (c : E) (p : E × E) : ℝ := objective c - ⟪p.1, p.2⟫
def pairValue (c : E) (p : E × E) : ℝ := deficit c p ^ 2 / ‖c - p.2‖ ^ 2

lemma tightPairs_finite (fin : A.Finite) (c : E) : (tightPairs A c).Finite := by
  have h : (tightAtoms A c).Finite := fin.subset (fun _ hu ↦ hu.1)
  exact (h.prod h).subset (fun _ hp ↦ hp.1)

private lemma support_ge (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    {u : E} (hu : u ∈ convexHull ℝ A) : objective c ≤ ⟪c, u⟫ := by
  have h := P.stationary (subset_convexHull ℝ _ hu)
  rw [derivative_apply, inner_sub_right, real_inner_self_eq_norm_sq] at h
  unfold objective
  linarith

/-- The optimum is a convex combination of tight atoms only. -/
lemma tight_hull (P : Problem (convexHull ℝ A) objective derivative c 2 2 D) :
    c ∈ convexHull ℝ (tightAtoms A c) := by
  let U := convexHull ℝ (tightAtoms A c)
  let S := {z | objective c ≤ ⟪c, z⟫ ∧ (⟪c, z⟫ = objective c → z ∈ U)}
  have inc : A ⊆ S := fun z hz ↦
    ⟨support_ge P (subset_convexHull ℝ _ hz), fun h ↦ subset_convexHull ℝ _ ⟨hz, h⟩⟩
  have cv : Convex ℝ S := by
    intro u hu w hw a b ha hb hab
    obtain ⟨lu, hitu⟩ := hu
    obtain ⟨lw, hitw⟩ := hw
    rcases ha.eq_or_lt with h|pa
    · subst a
      simp only [zero_add] at hab
      subst b
      simpa only [zero_smul, one_smul, zero_add] using (show w ∈ S from ⟨lw, hitw⟩)
    rcases hb.eq_or_lt with h|pb
    · subst b
      simp only [add_zero] at hab
      subst a
      simpa only [zero_smul, one_smul, add_zero] using (show u ∈ S from ⟨lu, hitu⟩)
    have su := mul_le_mul_of_nonneg_left lu ha
    have sw := mul_le_mul_of_nonneg_left lw hb
    have id := congrArg (· * objective c) hab
    have mix : ⟪c, a • u + b • w⟫ = a * ⟪c, u⟫ + b * ⟪c, w⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    refine ⟨by linarith only [su, sw, id, mix], ?_⟩
    intro h
    have eq1 := (mul_left_cancel₀ pa.ne' (show a * ⟪c, u⟫ = a * objective c by
      linarith only [su, sw, id, mix, h]))
    have eq2 := (mul_left_cancel₀ pb.ne' (show b * ⟪c, w⟫ = b * objective c by
      linarith only [su, sw, id, mix, h]))
    exact convex_convexHull ℝ _ (hitu eq1) (hitw eq2) ha hb hab
  exact (convexHull_min inc cv P.atom).2 (real_inner_self_eq_norm_sq _)

/-- The candidate pairs exist whether or not a long trajectory actually occurs. -/
theorem tightPairs_nonempty (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (hout : c ∉ A) : (tightPairs A c).Nonempty := by
  by_contra none
  let F := tightAtoms A c
  let S := {z | (∀ u ∈ F, objective c ≤ ⟪u, z⟫) ∧ ∃ u ∈ F, objective c < ⟪u, z⟫}
  have inc : F ⊆ S := by
    intro z hz
    refine ⟨fun w hw ↦ le_of_not_gt (fun h ↦ none ⟨(w, z), ⟨hw, hz⟩, h⟩), z, hz, ?_⟩
    rw [real_inner_self_eq_norm_sq]
    have ne : z ≠ c := fun he ↦ hout (he ▸ hz.1)
    have grow := P.growth (subset_convexHull ℝ _ (subset_convexHull ℝ A hz.1))
    have pos := sq_pos_of_pos (norm_sub_pos_iff.mpr ne)
    unfold objective at *
    linarith
  have cv : Convex ℝ S := by
    intro u hu w hw a b ha hb hab
    have id := congrArg (· * objective c) hab
    have mix (z : E) : ⟪z, a • u + b • w⟫ = a * ⟪z, u⟫ + b * ⟪z, w⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    constructor
    · intro z hz
      linarith only [id, mix z, mul_le_mul_of_nonneg_left (hu.1 z hz) ha,
        mul_le_mul_of_nonneg_left (hw.1 z hz) hb]
    rcases ha.eq_or_lt with h|pa
    · subst a
      rw [zero_add] at hab
      simpa only [hab, zero_smul, one_smul, zero_add] using hw.2
    obtain ⟨z, hz, lt⟩ := hu.2
    exact ⟨z, hz, by linarith only [id, mix z, mul_lt_mul_of_pos_left lt pa,
      mul_le_mul_of_nonneg_left (hw.1 z hz) hb]⟩
  obtain ⟨z, hz, h⟩ := (convexHull_min inc cv (tight_hull P)).2
  rw [real_inner_comm c z, hz.2] at h
  exact lt_irrefl _ h

lemma face_step (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {i : ℕ} (hi : x i ≠ c)
    (face : ⟪c, x (i+1)⟫ = objective c) :
    v i ∈ tightAtoms A c ∧ (t i < 1 → ⟪c, x i⟫ = objective c) := by
  have tx := (output_orthogonal P R hi).1
  have ax := support_ge P (R.feasible i)
  have av := support_ge P (R.atom_mem i)
  rw [R.step i, inner_add_right, real_inner_smul_right, real_inner_smul_right] at face
  have ev : ⟪c, v i⟫ = objective c := by
    apply mul_left_cancel₀ tx.ne'
    linarith only [mul_le_mul_of_nonneg_left ax (sub_nonneg.mpr (R.fraction i).2),
      mul_le_mul_of_nonneg_left av tx.le, face]
  refine ⟨⟨R.atom _, ev⟩, fun h ↦ ?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr h).ne'
  rw [ev] at face
  linarith only [face]

/-- An exact formula at the penultimate iterate, also valid when the preceding step
is full. The first component of the ordered pair is the earlier atom. -/
theorem penultimate_pair (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A) {i : ℕ}
    (hit : FirstHit x c (i + 2)) :
    (v i, v (i+1)) ∈ tightPairs A c ∧
    objective (x (i+1)) - objective c = pairValue c (v i, v (i+1)) ∧
    ⟪x (i+1), v (i+1)⟫ = ⟪v i, v (i+1)⟫ := by
  have hi : x i ≠ c := hit.2 i (by omega)
  have hw := last_face P R (j := i+1) hit
  obtain ⟨s, hs, hy, hgap⟩ := last_gap_exact P R hout (j := i+1) hit
  have face : ⟪c, x (i+1)⟫ = objective c := by
    rw [hy, ray, inner_add_right, real_inner_smul_right, hw, real_inner_self_eq_norm_sq]
    unfold objective
    ring
  have hu := (face_step P R hi face).1.2
  have hv : ⟪c, v (i+1)⟫ = objective c := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hw
    exact (sub_eq_zero.mp hw).symm
  have orth := (output_orthogonal P R hi).2
  rw [hy, ray_quadratic] at orth
  have pu : ⟪c, c - v i⟫ = 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, objective, sub_self]
  have e : ⟪c - v (i+1), c - v i⟫ = ⟪v i, v (i+1)⟫ - objective c := by
    rw [inner_sub_left, pu, inner_sub_right, real_inner_comm c (v (i+1)),
        real_inner_comm (v i) (v (i+1)), hv]
    ring
  rw [e, pu, hw] at orth
  have den : 0 < ‖c - v (i+1)‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (fun he ↦ hout (he.symm ▸ R.atom (i+1))))
  have gap : objective c - ⟪v i, v (i+1)⟫ = s * ‖c - v (i+1)‖ ^ 2 := by
    apply mul_left_cancel₀ hs.ne'
    linarith only [orth]
  have lt : ⟪v i, v (i+1)⟫ < objective c :=
    sub_pos.mp (gap.symm ▸ mul_pos hs den)
  refine ⟨⟨⟨⟨R.atom _, hu⟩, ⟨R.atom _, hv⟩⟩, lt⟩, ?_, ?_⟩
  · change _ = (objective c - ⟪v i, v (i+1)⟫) ^ 2 / ‖c - v (i+1)‖ ^ 2
    rw [gap, hgap]
    exact (eq_div_iff den.ne').mpr (by ring)
  · have wq : ‖c - v (i+1)‖ ^ 2 = objective (v (i+1)) - objective c := by
      rw [norm_sub_sq_real, hv]
      unfold objective
      ring
    rw [wq] at gap
    rw [hy, ray, inner_add_left, real_inner_smul_left, hv, inner_sub_left, hv,
      real_inner_self_eq_norm_sq]
    unfold objective at *
    linarith only [gap]

private lemma least_positive {α : Type*} {S : Set α} {f : α → ℝ}
    (fin : S.Finite) (hn : S.Nonempty) (pos : ∀ p ∈ S, 0 < f p) :
    ∃ a, 0 < a ∧ IsLeast (f '' S) a := by
  obtain ⟨a, ha, hm⟩ := (fin.image f).isCompact.exists_isMinOn (hn.image f)
     (show ContinuousOn id (f '' S) from continuous_id.continuousOn)
  refine ⟨a, ?_, ha, fun _ hx ↦ hm hx⟩
  obtain ⟨p, hp, rfl⟩ := ha
  exact pos p hp

theorem pair_minimum (fin : A.Finite)
    (P : Problem (convexHull ℝ A) objective derivative c 2 2 D) (hout : c ∉ A) :
    ∃ η, 0 < η ∧ IsLeast (pairValue c '' tightPairs A c) η := by
  apply least_positive (tightPairs_finite fin c) (tightPairs_nonempty P hout)
  intro p hp
  have hd : 0 < deficit c p := sub_pos.mpr hp.2
  have ne : c ≠ p.2 := fun eq ↦ hout (eq.symm ▸ hp.1.2.1)
  exact div_pos (sq_pos_of_pos hd) (sq_pos_of_pos (norm_sub_pos_iff.mpr ne))

/-- A horizon for all hits of length at least two, using the smallest explicit pair gap
on the supporting face. All constants are chosen before the run. -/
theorem face_horizon (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (hout : c ∉ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    let d := Metric.diam (convexHull ℝ A)
    ∃ η : ℝ, 0 < η ∧ IsLeast (pairValue c '' tightPairs A c) η ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        ∀ T : ℕ, FirstHit x c T → 2 ≤ T → (T : ℝ) + 2 ≤ 4 * d ^ 2 / η := by
  obtain ⟨h, hh⟩ : A.Nonempty := by
    by_contra n
    rw [Set.not_nonempty_iff_eq_empty.mp n, convexHull_empty] at hc
    exact hc
  have bound := (fin.isCompact_convexHull ℝ).isBounded
  have ne : c ≠ h := fun eq ↦ hout (eq.symm ▸ hh)
  have hd := Metric.diam_pos ⟨c, hc, h, subset_convexHull ℝ A hh, ne⟩ bound
  have P := problem (convex_convexHull ℝ A) hc opt hd (fun _ hy _ hz ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem bound hz hy)
  obtain ⟨η, epos, least⟩ := pair_minimum fin P hout
  refine ⟨η, epos, least, ?_⟩
  intro x v t R T hit hT
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hT
  rw [hi, Nat.add_comm] at hit ⊢
  obtain ⟨pair, eval, _⟩ := penultimate_pair P R hout hit
  have low := least.2 ⟨_, pair, eval.symm⟩
  have high := energy_le P R (Nat.succ_pos i)
  have main := (le_div_iff₀ (by positivity)).mp (low.trans high)
  rw [le_div_iff₀ epos, Nat.cast_add, Nat.cast_ofNat]
  rw [Nat.cast_succ] at main
  linarith only [main]

/-- A suffix of interior steps ending in a hit stays on the supporting face. -/
lemma support_suffix (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {m T : ℕ} (hit : FirstHit x c T)
    (inter : ∀ i, m ≤ i → i < T → t i < 1)
    (j : ℕ) (hj : j ≤ T) (hm : m ≤ j) : ⟪c, x j⟫ = objective c := by
  induction hj using Nat.decreasingInduction with
  | self => rw [hit.1, real_inner_self_eq_norm_sq]; rfl
  | of_succ j hj ih =>
    exact (face_step P R (hit.2 j hj) (ih (by omega))).2 (inter j hm hj)

private lemma interior_score (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {i : ℕ} (hi : x i ≠ c) (lt : t i < 1) :
    objective (x (i+1)) = (1 - t i) * objective (x i) + t i * ⟪x i, v i⟫ := by
  have orth := (output_orthogonal P R hi).2
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at orth
  have H : ⟪x (i+1), x (i+1)⟫ =
      (1-t i) * ⟪x (i+1), x i⟫ + t i * ⟪x (i+1), v i⟫ := by
    conv => lhs; rhs; rw [R.step i]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq] at H
  have h : objective (x (i+1)) = ⟪x i, x (i+1)⟫ := by
    rw [real_inner_comm, objective]
    apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
    linarith only [H, orth, congrArg (t i * ·) orth]
  rw [h]
  conv => lhs; rhs; rw [R.step i]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, objective]

/-- The final score controls every preceding score after the last full step.
Unlike the equal-norm argument, vertex lengths may vary. -/
theorem suffix_score (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {m k : ℕ} (hit : FirstHit x c (k + 1))
    (inter : ∀ i, m ≤ i → i ≤ k → t i < 1) {j : ℕ} (hj : m ≤ j) (jk : j ≤ k) :
    ⟪x j, v j⟫ ≤ ⟪x k, v k⟫ := by
  let S := Finset.Icc m k
  let price (i : ℕ) := ⟪x i, v i⟫
  obtain ⟨i, hi, big⟩ := S.exists_max_image price ⟨j, Finset.mem_Icc.mpr ⟨hj, jk⟩⟩
  obtain ⟨mi,ik⟩ := Finset.mem_Icc.mp hi
  apply (big j (Finset.mem_Icc.mpr ⟨hj, jk⟩)).trans
  let F (r : ℕ) := ⟪x i, x r⟫ - objective (x r)
  have step (r : ℕ) (mr : m ≤ r) (rk : r ≤ k) :
      F (r+1) = (1-t r)*F r + t r*(⟪x i, v r⟫ - price r) := by
    unfold F price
    rw [interior_score P R (hit.2 r (by omega)) (inter r mr rk), R.step r,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have low (r : ℕ) : price i ≤ ⟪x i, v r⟫ := by
    have a := R.oracle i _ (R.atom r)
    rw [derivative_apply, derivative_apply] at a
    unfold price
    linarith
  have nonneg (r : ℕ) (ir : i ≤ r) (rk : r ≤ k) : 0 ≤ F r := by
    induction r, ir using Nat.le_induction with
    | base => simp [F, objective]
    | succ r ir ih =>
      have h := Nat.le_of_succ_le rk
      rw [step r (mi.trans ir) h]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (R.fraction r).2) (ih h))
        (mul_nonneg (R.fraction r).1 (sub_nonneg.mpr
          ((big r (Finset.mem_Icc.mpr ⟨mi.trans ir,h⟩)).trans (low r))))
  have last : F (k+1) = 0 := by
    have e := support_suffix P R hit (m := m) (fun r mr hr ↦ inter r mr (by omega))
      i (by omega) mi
    unfold F
    rw [hit.1, real_inner_comm, e, sub_self]
  have ht := (output_orthogonal P R (hit.2 k (by omega))).1
  have z := step k (mi.trans ik) le_rfl
  apply (low k).trans
  apply le_of_mul_le_mul_left _ ht
  change t k * ⟪x i, v k⟫ ≤ t k * price k
  linarith only [last, z, mul_nonneg (sub_nonneg.mpr (R.fraction k).2) (nonneg k ik le_rfl)]

private lemma one_trial {j : ℕ} (R : Run A objective derivative x v t) {d r a : ℝ}
    (hd : ⟪x j, v j⟫ ≤ d) (hr : objective (v j) ≤ r) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    objective (x (j+1)) - d ≤
      (1-a)^2 * (objective (x j)-d) + a^2 * (r-d) := by
  have hs := R.search j a ha
  have ht := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * (1-a) * a from
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha.2)) ha.1)
  have hq := mul_le_mul_of_nonneg_left hr (sq_nonneg a)
  unfold objective at *
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs] at hs
  linarith only [hs, ht, hq]

private lemma scaled_estimate {k a b r : ℝ} (hk : 0 ≤ k) (h : (k+1)*a ≤ r)
    (hs : b ≤ (1 - 1/(k+2))^2 * a + (1/(k+2))^2 * r) : (k+2)*b ≤ r := by
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ k+1 by positivity)
  have hp : 0 < k+2 := by positivity
  field_simp at hs
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht, hs]

private lemma shifted_suffix (R : Run A objective derivative x v t) {m k : ℕ} {d r : ℝ}
    (hr : ∀ y ∈ convexHull ℝ A, objective y ≤ r)
    (hp : ∀ j, m ≤ j → j ≤ k → ⟪x j, v j⟫ ≤ d) {n : ℕ} (hn : m+n ≤ k+1) :
    ((n : ℝ)+1)*(objective (x (m+n)) - d) ≤ r-d := by
  induction n with
  | zero => simpa using sub_le_sub_right (hr _ (R.feasible m)) d
  | succ n ih =>
    have h : m+n ≤ k := by omega
    have hfrac : 1 / ((n : ℝ)+2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 2)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    rw [Nat.add_succ, Nat.cast_succ, show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    exact scaled_estimate (Nat.cast_nonneg n) (ih (by omega))
      (one_trial R (hp (m+n) (Nat.le_add_right _ _) h) (hr _ (R.atom_mem _)) hfrac)

/-- Linear estimate on any interior suffix. The price deficit is that of the last pair. -/
theorem suffix_linear (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A)
    {i m : ℕ} (hit : FirstHit x c (i+2))
    (inter : ∀ j, m ≤ j → j < i+2 → t j < 1)
    {r δ : ℝ} (hr : ∀ y ∈ convexHull ℝ A, objective y ≤ r)
    (hδ : ∀ p ∈ tightPairs A c, δ ≤ deficit c p) :
    ((i+2-m : ℕ) : ℝ) * δ ≤ r - objective c := by
  by_cases hm : m ≤ i+2
  · obtain ⟨mem, _, cost⟩ := penultimate_pair P R hout hit
    let d := ⟪x (i+1), v (i+1)⟫
    have cut : δ ≤ objective c - d := by rw [show d = _ from cost]; exact hδ _ mem
    have hp (j) (a : m ≤ j) (b : j ≤ i+1) : ⟪x j, v j⟫ ≤ d :=
      suffix_score P R (k := i+1) hit (fun j h h' ↦ inter j h (by omega)) a b
    have hs := shifted_suffix R hr hp (n := i+2-m) (by omega)
    rw [show m+(i+2-m) = i+2 by omega, hit.1] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℝ) (i+2-m))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.cast_zero, zero_mul]
    apply sub_nonneg.mpr
    exact hr _ (hit.1 ▸ R.feasible _)

/-- A strictly lower sublevel excludes full steps without a hypothesis on ties. -/
lemma interior_after (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {ν : ℝ} (hp : 0 < ν)
    (lo : ∀ w ∈ A, ν ≤ objective w - objective c)
    {i : ℕ} (hi : ⌊4 * D ^ 2 / ν⌋₊ - 3 ≤ i) : t i < 1 := by
  apply (R.fraction i).2.lt_of_ne
  intro full
  have eq : x (i+1) = v i := by simpa only [full, sub_self, zero_smul,
    one_smul, zero_add] using R.step i
  have h := energy_le P R (Nat.succ_pos i)
  rw [eq] at h
  have ge := (le_div_iff₀ (by positivity)).mp ((lo _ (R.atom i)).trans h)
  have fl : ⌊4 * D ^ 2 / ν⌋₊ < i+1+3 := by omega
  have lt := (Nat.floor_lt (show 0 ≤ 4 * D ^ 2 / ν by positivity)).mp fl
  rw [div_lt_iff₀ hp, Nat.cast_add, Nat.cast_ofNat] at lt
  linarith only [lt, ge]

lemma radius_on_hull {r : ℝ} (hr : ∀ z ∈ A, objective z ≤ r) :
    ∀ z ∈ convexHull ℝ A, objective z ≤ r := by
  intro z hz
  have inc : A ⊆ Metric.closedBall (0:E) (Real.sqrt r) := by
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg a) ((sq_nonneg ‖a‖).trans (hr a ha))).mpr (hr a ha)
  have bound := convexHull_min inc (convex_closedBall _ _) hz
  rw [Metric.mem_closedBall, dist_zero_right] at bound
  have nr : 0 ≤ r := by
    have ne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hz
      exact hz
    obtain ⟨a,ha⟩ := ne
    exact (sq_nonneg _).trans (hr a ha)
  exact (Real.le_sqrt (norm_nonneg z) nr).mp bound

/-- The two uniform estimates for arbitrary vertex lengths. All extrema are nonempty. -/
theorem two_horizons (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (hout : c ∉ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    let d := Metric.diam (convexHull ℝ A)
    ∃ η δ ν r : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ν ∧
      IsLeast (pairValue c '' tightPairs A c) η ∧
      IsLeast (deficit c '' tightPairs A c) δ ∧
      IsLeast ((fun a ↦ objective a - objective c) '' A) ν ∧
      IsGreatest (objective '' A) r ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        ∀ T : ℕ, FirstHit x c T → 2 ≤ T →
          (T : ℝ) + 2 ≤ 4 * d ^ 2 / η ∧
          ((T - (⌊4 * d ^ 2 / ν⌋₊ - 3) : ℕ) : ℝ) * δ ≤ r - objective c := by
  have ne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hc
    exact hc
  obtain ⟨u, hu⟩ := ne
  have bound := (fin.isCompact_convexHull ℝ).isBounded
  have cu : c ≠ u := fun eq ↦ hout (eq.symm ▸ hu)
  have hd := Metric.diam_pos ⟨c, hc, u, subset_convexHull ℝ A hu, cu⟩ bound
  have P := problem (convex_convexHull ℝ A) hc opt hd (fun _ hy _ hz ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem bound hz hy)
  obtain ⟨η, he, lowe, time⟩ := face_horizon fin hc hout opt
  obtain ⟨δ, hδ, lowδ⟩ := least_positive (f := deficit c)
    (tightPairs_finite fin c) (tightPairs_nonempty P hout)
    (fun _ hp ↦ sub_pos.mpr hp.2)
  have pos (a : E) (ha : a ∈ A) : 0 < objective a - objective c := by
    have neq : a ≠ c := fun eq ↦ hout (eq ▸ ha)
    have ha' := subset_convexHull ℝ _ (subset_convexHull ℝ A ha)
    exact lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2/2)
      (sq_pos_of_pos (norm_sub_pos_iff.mpr neq))) (P.growth ha')
  obtain ⟨ν,hν,lowν⟩ := least_positive (f := fun a ↦ objective a - objective c)
    fin ⟨u,hu⟩ pos
  obtain ⟨r, hr, maxr⟩ := (fin.image objective).isCompact.exists_isMaxOn
    (Nonempty.image objective ⟨u,hu⟩)
    (show ContinuousOn id (objective '' A) from continuous_id.continuousOn)
  have hi : IsGreatest (objective '' A) r := ⟨hr, fun _ hy ↦ maxr hy⟩
  refine ⟨η, δ, ν, r, he, hδ, hν, lowe, lowδ, lowν, hi, ?_⟩
  intro x v t R T hit hT
  refine ⟨time x v t R T hit hT, ?_⟩
  obtain ⟨i, eq⟩ := Nat.exists_eq_add_of_le hT
  rw [eq, Nat.add_comm] at hit ⊢
  exact suffix_linear P R hout hit
    (fun _ hj _ ↦ interior_after P R hν (fun a ha ↦ lowν.2 ⟨a, ha, rfl⟩) hj)
    (radius_on_hull (fun z hz ↦ hi.2 ⟨z, hz, rfl⟩))
    (fun p hp ↦ lowδ.2 ⟨p, hp, rfl⟩)

private lemma no_full_equal (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) {r : ℝ} (rad : ∀ z ∈ A, objective z = r)
    {i : ℕ} (hne : x i ≠ c) : t i < 1 := by
  apply (R.fraction i).2.lt_of_ne
  intro full
  have hv := rad _ (R.atom i)
  have hx := radius_on_hull (fun z h ↦ (rad z h).le) _ (R.feasible i)
  have hstep := one_trial R (j := i) le_rfl hv.le (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by
    constructor <;> norm_num)
  have hgap := P.gap_growth R.on_hull i
  have hpos := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [gap, map_sub, derivative_apply, derivative_apply, real_inner_self_eq_norm_sq] at hgap
  have eq : x (i+1) = v i := by simpa only [full, sub_self, zero_smul,
    one_smul, zero_add] using R.step i
  rw [eq, hv] at hstep
  unfold objective at *
  linarith only [hx, hstep, hgap, hpos]

/-- In the equal-radius case the estimate has no initial offset. The minimum is taken
only over ordered pairs in the supporting face. -/
theorem tight_linear (fin : A.Finite) (hc : c ∈ convexHull ℝ A) (hout : c ∉ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) {r : ℝ} (rad : ∀ z ∈ A, objective z = r) :
    ∃ δ : ℝ, 0 < δ ∧ IsLeast (deficit c '' tightPairs A c) δ ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        ∀ T : ℕ, FirstHit x c T → (T : ℝ) * δ ≤ r - objective c := by
  obtain ⟨D, hD, hd⟩ := finite_diameter fin
  have P := problem (convex_convexHull ℝ A) hc opt hD hd
  obtain ⟨δ,hδ,least⟩ := least_positive (f := deficit c) (tightPairs_finite fin c)
    (tightPairs_nonempty P hout) (fun _ hp ↦ sub_pos.mpr hp.2)
  have le : δ ≤ r - objective c := by
    obtain ⟨p, hp, ep⟩ := least.1
    have a := subset_convexHull ℝ A hp.1.1.1
    have b := subset_convexHull ℝ A hp.1.2.1
    have mid := opt (convex_convexHull ℝ A a b
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num : (1/2:ℝ)+1/2=1))
    have ea := rad _ hp.1.1.1
    have eb := rad _ hp.1.2.1
    change objective c ≤ objective _ at mid
    unfold objective at mid ea eb ⊢
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at mid
    unfold deficit objective at ep
    linarith only [ea, eb, mid, ep]
  refine ⟨δ, hδ, least, ?_⟩
  intro x v t R T hit
  match T with
  | 0 => norm_num; linarith
  | 1 => simpa only [Nat.cast_one, one_mul] using le
  | n+2 =>
    have bound := suffix_linear P R hout (m := 0) hit
      (fun i _ hi ↦ no_full_equal P R rad (hit.2 i hi))
      (radius_on_hull (fun z hz ↦ (rad z hz).le))
      (fun p hp ↦ least.2 ⟨p, hp, rfl⟩)
    simpa only [Nat.sub_zero] using bound

end FW.Quadratic
end
