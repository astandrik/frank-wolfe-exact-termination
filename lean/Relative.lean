import Vertex

/-!
# Uniform relative decay is equivalent to a common hitting deadline at a vertex

The lower bound compares the initial gap with the gap at any sufficiently
late iterate conditional on the run not having arrived yet.
-/

noncomputable section
namespace FW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Set E} {f : E → ℝ} {g : E → E →ₗ[ℝ] ℝ} {c : E}
  {h : E →ₗ[ℝ] ℝ} {μ L D H : ℝ} {x v : ℕ → E} {t : ℕ → ℝ}

/-- A single uniform time by which all admissible runs are at the minimizer. -/
def CommonTime (A : Set E) (f : E → ℝ) (g : E → E →ₗ[ℝ] ℝ) (c : E) : Prop :=
  ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t → x N = c

/-- Uniform decay of the objective error relative to its initial size.
The multiplicative formulation covers starts at c without dividing by zero. -/
def UniformRelative (A : Set E) (f : E → ℝ) (g : E → E →ₗ[ℝ] ℝ) (c : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t →
    ∀ i : ℕ, N ≤ i → f (x i) - f c ≤ ε * (f (x 0) - f c)

private lemma before (P : Problem A f g c μ L D) (R : Run A f g x v t)
    (hm : 0 < μ) {i : ℕ} (ne : x i ≠ c) : ∀ j ≤ i, x j ≠ c :=
  fun _ hj e ↦ ne (P.stays R (P.unique hm) hj e)

private lemma support_retained (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (R : Run A f g x v t) (hm : 0 < μ) {i : ℕ} (ne : x i ≠ c) :
    g c (x 0 - c) ≤ g c (x i - c) + g c (x 0 - c) * h (x i - c) := by
  let a := g c (x 0 - c)
  let ℓ := g c + a • h
  have pos : 0 ≤ a := P.stationary R.start
  change a ≤ ℓ (x i - c)
  induction i with
  | zero =>
    have nonneg := S.distance P R.start
    have hp : 0 ≤ h (x 0 - c) :=
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans nonneg) P.diam_pos
    exact le_add_of_nonneg_right (mul_nonneg pos hp)
  | succ i ih =>
    have hv : v i ≠ c := fun e ↦ ne (P.hit_of_atom R (P.unique hm) e)
    have good : a ≤ ℓ (v i - c) :=
      le_add_of_nonneg_of_le (P.stationary (R.atom_mem i))
        (le_mul_of_one_le_right pos (S.separates _ (R.atom i) hv))
    have prev := ih (before P R hm ne i (Nat.le_succ i))
    have split : x (i+1) - c = (1-t i) • (x i-c) + t i • (v i-c) := by
      rw [R.step, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
    rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr (R.fraction i).2),
      mul_le_mul_of_nonneg_left good (R.fraction i).1]

/-- Every run which is still active after the fixed entry time retains
a uniform fraction of its initial objective gap. -/
theorem Exposes.relative_floor (S : Exposes A c h D H) (P : Problem A f g c μ L D)
    (hm : 0 < μ) (R : Run A f g x v t) {i : ℕ}
    (hi : ⌈16 * condition μ L D H⌉₊ ≤ i) (ne : x i ≠ c) :
    min (1/2) (1 / condition μ L D H) * (f (x 0) - f c) ≤ f (x i) - f c := by
  let q : ℝ := min (1/2) (1 / condition μ L D H)
  have hk : 0 < condition μ L D H := zero_lt_one.trans_le (S.condition_ge P hm)
  have hq : 0 < q := lt_min (by norm_num) (one_div_pos.mpr hk)
  have h1 : q ≤ 1/2 := min_le_left _ _
  have h2 : q ≤ 1 / condition μ L D H := min_le_right _ _
  have h0 := P.stationary R.start
  have hc := ((le_abs_self _).trans (S.bound (x i - c))).trans (S.close P R hm hi)
  have lin : q * g c (x 0 - c) ≤ g c (x i - c) := by
    linarith only [support_retained S P R hm ne, mul_le_mul_of_nonneg_right h1 h0,
      mul_le_mul_of_nonneg_left hc h0]
  have d := S.distance_before P R (P.unique hm) (before P R hm ne)
  have hD := P.diam_pos
  have hH := S.pos
  have hL := P.smooth_pos
  have quad : q * (L / 2 * ‖x 0 - c‖ ^ 2) ≤ μ / 2 * ‖x i - c‖ ^ 2 := by
    calc
      _ ≤ (1 / condition μ L D H) * (L / 2 * ‖x 0 - c‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = μ / 2 * (‖x 0 - c‖ / (D * H)) ^ 2 := by unfold condition; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) d 2) (by positivity)
  change q * (f (x 0) - f c) ≤ _
  linarith only [lin,quad,P.lower c P.feasible (x i) (R.feasible i),
    mul_le_mul_of_nonneg_left (P.upper c P.feasible _ R.start) hq.le]

/-- A single multiplicative improvement below the floor at a fixed index
forces arrival by the larger of that index and the entry time. -/
theorem Exposes.common_of_reduction (S : Exposes A c h D H)
    (P : Problem A f g c μ L D) (hm : 0 < μ) {ε : ℝ}
    (hε : ε < min (1/2) (1 / condition μ L D H)) {n : ℕ}
    (red : ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t →
      f (x n) - f c ≤ ε * (f (x 0) - f c)) :
    ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t →
      x (max n ⌈16 * condition μ L D H⌉₊) = c := by
  intro x v t R
  by_contra ne
  let i := max n ⌈16 * condition μ L D H⌉₊
  have hf := S.relative_floor P hm R (i := i) (le_max_right _ _) ne
  have hp : 0 < f (x 0) - f c := sub_pos.mpr (lt_of_le_of_ne
    (P.optimal _ R.start) (fun e ↦ before P R hm ne 0 (Nat.zero_le _) (P.unique hm _ R.start e.symm)))
  have mon : f (x i) ≤ f (x n) := R.antitone (le_max_left _ _)
  exact (mul_lt_mul_of_pos_right hε hp).not_ge (hf.trans ((sub_le_sub mon (le_refl (f c))).trans (red x v t R)))

/-- Uniform relative convergence holds exactly when all admissible runs
reach the minimizer within a common number of steps. -/
theorem uniform_relative_iff (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (hm : 0 < μ) : UniformRelative A f g c ↔ CommonTime A f g c := by
  constructor
  · intro rel
    have hk : 0 < condition μ L D H := zero_lt_one.trans_le (S.condition_ge P hm)
    have hq : 0 < min (1/2) (1 / condition μ L D H) :=
      lt_min (by norm_num) (one_div_pos.mpr hk)
    obtain ⟨n,red⟩ := rel _ (half_pos hq)
    exact ⟨_,S.common_of_reduction P hm (half_lt_self hq)
      (n := n) (fun x v t R ↦ red x v t R _ le_rfl)⟩
  · rintro ⟨n,bound⟩ ε hε
    refine ⟨n,fun x v t R i hi ↦ ?_⟩
    rw [P.stays R (P.unique hm) hi (bound x v t R), sub_self]
    exact mul_nonneg hε.le (sub_nonneg.mpr (P.optimal _ R.start))

/-- One fixed, strict worst-case improvement is equivalent to a common deadline.
The quantifiers allow the minimizing atom to change arbitrarily at ties. -/
theorem block_reduction_iff (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (hm : 0 < μ) :
    (∃ n : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t →
        f (x n) - f c ≤ q * (f (x 0) - f c)) ↔ CommonTime A f g c := by
  constructor
  · rintro ⟨n,q,hq,hlt,red⟩
    have hk : 0 < condition μ L D H := zero_lt_one.trans_le (S.condition_ge P hm)
    have hfloor : 0 < min (1/2) (1 / condition μ L D H) :=
      lt_min (by norm_num) (one_div_pos.mpr hk)
    obtain ⟨k,small⟩ := exists_pow_lt_of_lt_one hfloor hlt
    refine ⟨_, S.common_of_reduction P hm small (n := k*n) ?_⟩
    intro x v t R
    clear small
    induction k with
    | zero => simp
    | succ k ih =>
      let d := k*n
      have tail : Run A f g (fun i ↦ x (d+i)) (fun i ↦ v (d+i)) (fun i ↦ t (d+i)) :=
        ⟨R.feasible _,fun _ ↦ R.atom _,fun _ ↦ R.oracle _,fun _ ↦ R.fraction _,
          fun _ ↦ R.step _,fun _ ↦ R.search _⟩
      have step := red _ _ _ tail
      rw [Nat.succ_mul,pow_succ',mul_assoc]
      exact step.trans (mul_le_mul_of_nonneg_left ih hq)
  · rintro ⟨n,bound⟩
    refine ⟨n,0,le_rfl,zero_lt_one,fun x v t R ↦ ?_⟩
    rw [bound x v t R,sub_self,zero_mul]

/-- Without a common deadline, the worst relative error equals one as
a supremum at every fixed index, even if the index is very large. -/
theorem nearly_unchanged (P : Problem A f g c μ L D) (S : Exposes A c h D H)
    (hm : 0 < μ) (long : ¬ CommonTime A f g c) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) :
    ∃ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t ∧
      0 < f (x 0) - f c ∧
      q * (f (x 0) - f c) < f (x n) - f c ∧ f (x n) - f c ≤ f (x 0) - f c := by
  have no : ¬ ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A f g x v t →
      f (x n) - f c ≤ q * (f (x 0) - f c) :=
    fun b ↦ long ((block_reduction_iff P S hm).mp ⟨n,q,hq,lt,b⟩)
  push Not at no
  obtain ⟨x,v,t,R,h⟩ := no
  have mon : f (x n) ≤ f (x 0) := R.antitone (Nat.zero_le n)
  have pos := mul_nonneg hq (sub_nonneg.mpr (P.optimal _ R.start))
  exact ⟨x,v,t,R,lt_of_lt_of_le (pos.trans_lt h) (sub_le_sub mon le_rfl),h,sub_le_sub mon le_rfl⟩

end FW
end
