import Tetra
import Analysis

/-!
# A fixed problem with finite but unbounded exact times

The squared Euclidean objective is written in coordinates. Lean's product norm on triples
is the maximum norm, so we use curvature constants 2 and 6 for the common interface.
The objective, the oracle and the exact line search are unchanged.
-/

set_option autoImplicit false

namespace FrankWolfe.Tetra

open FW

noncomputable section

/-- All and only the four vertices. -/
def atoms : Set Point := {y | Vertex y}

theorem finite_atoms : atoms.Finite := by
  have h : atoms = {0, u, v, w} := by ext x; simp [atoms, Vertex]
  rw [h]
  exact Set.toFinite _

/-- The linear objective is the differential of the squared Euclidean norm. -/
def grad (p : Point) : Point →ₗ[ℝ] ℝ where
  toFun z := 2 * dot p z
  map_add' a b := by simp [dot]; ring
  map_smul' t a := by simp [dot]; ring

private lemma bounds_q (p : Point) : ‖p‖ ^ 2 ≤ q p ∧ q p ≤ 3 * ‖p‖ ^ 2 := by
  have b : |p.1| ≤ ‖p‖ ∧ |p.2.1| ≤ ‖p‖ ∧ |p.2.2| ≤ ‖p‖ := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h : q p = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by simp only [q, dot, sq]
  rw [h]
  constructor
  · rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_choice |p.1| (max |p.2.1| |p.2.2|) with hb | hb
    · rw [hb, sq_abs]
      nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
    · rw [hb]
      rcases max_choice |p.2.1| |p.2.2| with he | he <;> rw [he, sq_abs] <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  · have sqle {r : ℝ} (hr : |r| ≤ ‖p‖) : r ^ 2 ≤ ‖p‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
    linarith only [sqle b.1, sqle b.2.1, sqle b.2.2]

private lemma size {p : Point} (hp : p ∈ convexHull ℝ atoms) : ‖p‖ ≤ 2 := by
  obtain ⟨a,b,c,ha,hb,hc,h,rfl⟩ := (feasible_iff _).mpr hp
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [combo, max_le_iff, abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

private lemma expand (p z : Point) : q z = q p + grad p (z - p) + q (z - p) := by
  simp [grad, q, dot]
  ring

/-- The same example satisfies the hypotheses of the general theorem. -/
theorem tetra_problem : Problem atoms q grad 0 2 6 4 where
  atom := Or.inl rfl
  mu_nonneg := by norm_num
  mu_le := by norm_num
  smooth_pos := by norm_num
  diam_pos := by norm_num
  diam a ha b hb := (norm_sub_le _ _).trans (by linarith only [size ha, size hb])
  optimal x _ := by rw [(q_zero_iff _).mpr rfl]; exact q_nonneg _
  lower x _ y _ := by linarith only [expand x y, (bounds_q (y - x)).1]
  upper x _ y _ := by linarith only [expand x y, (bounds_q (y - x)).2]

theorem full_run (x : ℕ → Point) :
    (Feasible (x 0) ∧ ∀ i, Step (x i) (x (i+1))) ↔
      ∃ b t, Run atoms q grad x b t := by
  constructor
  · rintro ⟨hx, h⟩
    unfold Step LineMin at h
    choose b hb ho hl using h
    choose t ht hu he using fun i ↦ (hl i).1
    refine ⟨b, t, (feasible_iff _).mp hx, hb, ?_, fun i ↦ ⟨ht i, hu i⟩, he, ?_⟩
    · exact fun i z hz ↦ mul_le_mul_of_nonneg_left (ho i z hz) (by norm_num : (0:ℝ) ≤ 2)
    · exact fun i _ hs ↦ (hl i).2 _ hs.1 hs.2
  · rintro ⟨b, t, R⟩
    refine ⟨(feasible_iff _).mpr R.start, fun i ↦ ⟨b i, R.atom i, ?_,
      ⟨t i, (R.fraction i).1, (R.fraction i).2, R.step i⟩, ?_⟩⟩
    · exact fun z hz ↦ (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp (R.oracle i z hz)
    · exact fun s hl hu ↦ R.search i s ⟨hl,hu⟩

/-- The gradient used by the oracle is the true derivative, including on the boundary. -/
theorem grad_eq (p : Point) : (fderiv ℝ q p).toLinearMap = grad p := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) p
  have hs := ((hid.fst.mul hid.fst).add (hid.snd.fst.mul hid.snd.fst)).add
    (hid.snd.snd.mul hid.snd.snd)
  have hc : Continuous (grad p) := by
    change Continuous (fun z ↦ 2 * dot p z)
    unfold dot
    fun_prop
  have h : HasFDerivAt q (⟨grad p, hc⟩ : Point →L[ℝ] ℝ) p := by
    convert! hs using 1
    apply ContinuousLinearMap.ext
    intro z
    simp [grad, dot]
    ring
  rw [h.fderiv]

def linear : Point →ₗ[ℝ] ℝ where
  toFun p := p.1 + 2 * p.2.2
  map_add' p z := by simp; ring
  map_smul' r p := by simp; ring

theorem tetra_exposes : Exposes atoms 0 linear 4 3 where
  pos := by norm_num
  scale := by norm_num
  bound z := by
    change |z.1 + 2 * z.2.2| ≤ 3 * ‖z‖
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h : |z.1| ≤ ‖z‖ ∧ |z.2.2| ≤ ‖z‖ := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
    linarith only [h.1, h.2]
  separates z hz hn := by
    change Vertex z at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hn rfl).elim
    all_goals norm_num [linear, u, v, w]

/-- Common run predicate stated with the actual extreme points and Fréchet derivative. -/
def Exact (x : ℕ → Point) : Prop :=
  ∃ b t, Run ((convexHull ℝ atoms).extremePoints ℝ) q
    (fun p ↦ (fderiv ℝ q p).toLinearMap) x b t

theorem exact_iff (x : ℕ → Point) : Exact x ↔ ∃ b t, Run atoms q grad x b t := by
  have hv : (convexHull ℝ atoms).extremePoints ℝ = atoms :=
    Set.ext fun p ↦ (vertex_iff_extreme p).symm
  unfold Exact
  rw [hv, show (fun p ↦ (fderiv ℝ q p).toLinearMap) = grad from funext grad_eq]

theorem exact_from {p : Point} (hp : p ∈ convexHull ℝ atoms) :
    ∃ x, Exact x ∧ x 0 = p := by
  have hq : Continuous q := by unfold q dot; fun_prop
  obtain ⟨x, b, t, R, rfl⟩ := FW.exists_run (G := grad) finite_atoms hq.continuousOn hp
  exact ⟨x, (exact_iff x).mpr ⟨b,t,R⟩, rfl⟩

theorem exact_orbit {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16) : Exact (orbit e) := by
  apply (exact_iff _).mpr
  apply (full_run _).mp
  refine ⟨start_feasible he hb, ?_⟩
  intro i
  obtain ⟨_, ⟨hv, ho, _⟩, hl⟩ := orbit_valid he hb i
  exact ⟨_, hv, ho, hl⟩

/-- Every trajectory hits, regardless of ties, with an explicit upper bound. -/
theorem exact_hits {x : ℕ → Point} (r : Exact x) :
    ∃ T, Hits x T ∧ (x 0 ≠ 0 → (T : ℝ) ≤ timeBound 2 6 4 3 ‖x 0‖) := by
  obtain ⟨b, t, R⟩ := (exact_iff _).mp r
  obtain ⟨T, h⟩ := strong_finite_hit tetra_problem tetra_exposes R (by norm_num)
  refine ⟨T, h, fun hx ↦ ?_⟩
  simpa only [sub_zero] using logarithmic_bound tetra_problem tetra_exposes R (by norm_num) hx h

/-- The same fixed tetrahedron has a uniform geometric bound on the absolute error. -/
theorem exact_decay :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ x : ℕ → Point, Exact x → ∀ i, q (x i) ≤ C * r ^ i := by
  have bound (z : Point) : |grad 0 z| ≤ 0 * ‖z‖ := by simp [grad, dot]
  obtain ⟨C, r, hC, hr, r1, h⟩ := absolute_geometric tetra_problem tetra_exposes
    (by norm_num) le_rfl bound
  refine ⟨C, r, hC, hr, r1, ?_⟩
  intro x hr
  obtain ⟨b, t, R⟩ := (exact_iff _).mp hr
  simpa only [(q_zero_iff 0).mpr rfl, sub_zero] using h x b t R

/-- Interior dyadic starts give arbitrarily long finite trajectories under *all* choices. -/
theorem exact_unbounded (N : ℕ) :
    ∃ p ∈ interior (convexHull ℝ atoms), (∃ x, Exact x ∧ x 0 = p) ∧
      ∃ T : ℕ, N < T ∧ ∀ x, Exact x → x 0 = p → Hits x T := by
  let e := dyadic (N+5)
  have he : 0 < e := by unfold e dyadic; positivity
  have hb : e ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h := pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) (show 4 ≤ N+5 by omega)
    norm_num at h
    exact h
  obtain ⟨T, hn, _, _, _, ht⟩ := unbounded N
  refine ⟨start e, start_mem_interior he hb, ⟨orbit e, exact_orbit he hb, rfl⟩, T, hn, ?_⟩
  intro x hr hs
  have steps := ((full_run x).mpr ((exact_iff x).mp hr)).2
  exact (ht x ⟨hs, fun i _ _ ↦ steps i⟩).2.1

/-- The bounds hold with any tie decisions for a real parameter. -/
theorem precise_time {e : ℝ} (he : 0 < e) (hb : e ≤ 1 / 16)
    {xs : ℕ → Point} (hx : Exact xs) (hs : xs 0 = start e) :
    ∃ T : ℕ, Hits xs T ∧
      |(T : ℝ) - Real.log (1 / e) / Real.log (5 / 3)| ≤ 5 ∧
      8 / 35 ≤ q (xs (T - 1)) / q (xs 0) ∧
      |q (xs (T - 1)) / q (xs 0) - 9 / 14| ≤ 4 * e := by
  have steps := ((full_run xs).mpr ((exact_iff xs).mp hx)).2
  obtain ⟨_, h, _⟩ := tetrahedron he hb
  obtain ⟨T, _, hit, tm, lb, err⟩ := (h.arbitrary_runs he hb xs
    ⟨hs, fun i _ _ ↦ steps i⟩).2
  rw [hs]
  exact ⟨T, hit, tm, lb, err⟩

/-- Every start has a run. Every run terminates. No integer works for all starts. -/
theorem pointwise_not_uniform :
    (∀ p ∈ convexHull ℝ atoms, ∃ x, Exact x ∧ x 0 = p) ∧
    (∀ x, Exact x → ∃ T, Hits x T) ∧
    ¬ ∃ N : ℕ, ∀ x, Exact x → ∃ i ≤ N, x i = 0 := by
  refine ⟨fun _ hp ↦ exact_from hp, ?_, ?_⟩
  · intro x hx
    obtain ⟨T, ht, _⟩ := exact_hits hx
    exact ⟨T, ht⟩
  · rintro ⟨N, hN⟩
    obtain ⟨p, _, ⟨x, r, eq⟩, T, lt, all⟩ := exact_unbounded N
    obtain ⟨i, hi, he⟩ := hN x r
    exact (all x r eq).2 _ (hi.trans_lt lt) he

/-- A uniform geometric envelope holds for absolute gaps but fails for relative gaps. -/
theorem absolute_not_relative :
    (∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ x : ℕ → Point, Exact x → ∀ i, q (x i) ≤ C * r ^ i) ∧
    ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ x : ℕ → Point, Exact x → ∀ i, q (x i) ≤ C * r ^ i * q (x 0) := by
  refine ⟨exact_decay, ?_⟩
  rintro ⟨C, r, hC, hr, r1, env⟩
  obtain ⟨k, T, hk, _, _, bad⟩ := no_uniform_relative_rate C r hC hr r1
  have he : 0 < dyadic k := by unfold dyadic; positivity
  have hb : dyadic k ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h := pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) hk
    norm_num at h
    exact h
  exact bad.not_ge (env _ (exact_orbit he hb) (T - 1))

end
end FrankWolfe.Tetra
