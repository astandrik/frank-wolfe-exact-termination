import Pairs

/-!
# Local obstruction and the criterion for pointwise termination

The dimension condition is expressed by proportionality of displacements
from the minimizer. No ambient dimension, distribution of starting points,
or rule for ties is built into this predicate.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace FW.Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Set E} {c : E} {D : ℝ} {x v : ℕ → E} {t : ℕ → ℝ}

/-- For c in C this says that C has affine dimension at most one,
including the singleton case. -/
def OnOneLine (C : Set E) (c : E) : Prop :=
  ∀ p ∈ C, p ≠ c → ∀ q ∈ C, ∃ r : ℝ, q - c = r • (p - c)

private lemma lin_ind {p q : E} (np : p ≠ (0:E)) (free : ∀ r : ℝ, q ≠ r • p)
    {α β : ℝ} (eq : α • p + β • q = 0) : α = 0 ∧ β = 0 := by
  have hz : β = 0 := by
    by_contra ne
    apply free (-α/β)
    have h : β • q = -α • p := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right eq
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ ne]
  subst β
  simp only [zero_smul,add_zero] at eq
  exact ⟨(smul_eq_zero.mp eq).resolve_right np,rfl⟩

private lemma avoid_atoms (fin : A.Finite) (many : ¬ OnOneLine (convexHull ℝ A) c) :
    ∃ y ∈ convexHull ℝ A, y ≠ c ∧
      ∀ w ∈ A, ∀ k : ℝ, y - c ≠ k • (c - w) := by
  unfold OnOneLine at many
  push Not at many
  obtain ⟨p,hp,pc,q,hq,free⟩ := many
  have np := sub_ne_zero.mpr pc
  let z (s : ℝ) := (1-s) • (p-c) + s • (q-c)
  have nz (s : ℝ) : z s ≠ 0 := by
    intro he
    obtain ⟨a,b⟩ := lin_ind np free he
    linarith
  let bad (w : E) : Set ℝ := {s | ∃ k : ℝ, z s = k • (c-w)}
  have thin (w : E) : (bad w).Subsingleton := by
    rintro s ⟨k,hk⟩ u ⟨l,hl⟩
    have nk : k ≠ 0 := by
      intro e
      exact nz s (by simpa only [e,zero_smul] using hk)
    have eq : (l*(1-s)-k*(1-u)) • (p-c) + (l*s-k*u) • (q-c) = 0 := by
      calc
        _ = l • z s - k • z u := by unfold z; module
        _ = 0 := by rw [hk,hl,smul_comm,sub_self]
    obtain ⟨a,b⟩ := lin_ind np free eq
    have e : l = k := by linarith only [a,b]
    rw [e] at b
    exact mul_left_cancel₀ nk (sub_eq_zero.mp b)
  have all : (⋃ w ∈ A, bad w).Finite := fin.biUnion (fun w _ ↦ (thin w).finite)
  obtain ⟨s,hs,good⟩ := (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).exists_notMem_finite all
  let y := (1-s) • p + s • q
  have eq : y - c = z s := by unfold y z; module
  refine ⟨y,convex_convexHull ℝ A hp hq (sub_nonneg.mpr hs.2.le) hs.1.le
    (sub_add_cancel _ _),?_,?_⟩
  · intro e
    exact nz s (eq.symm.trans (sub_eq_zero.mpr e))
  · intro w hw k e
    exact good (Set.mem_iUnion₂.mpr ⟨w,hw,k,eq.symm.trans e⟩)

/-- In the open sublevel below the two-step obstruction every finite hit
from a nonoptimal point must be a direct step toward c. -/
theorem direct_near (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (R : Run A objective derivative x v t) (hout : c ∉ A)
    {η : ℝ} (low : IsLeast (pairValue c '' tightPairs A c) η)
    (small : objective (x 0) - objective c < η)
    (not0 : x 0 ≠ c) {T : ℕ} (first : FirstHit x c T) :
    T = 1 ∧ ∃ u ∈ A, ∃ s : ℝ, 0 < s ∧ x 0 = ray c u s := by
  match T with
  | 0 => exact (not0 first.1).elim
  | 1 => exact ⟨rfl, v 0, R.atom 0, last_ray R hout not0 first.1⟩
  | i+2 =>
    obtain ⟨mem,eq,_⟩ := penultimate_pair P R hout first
    have le : η ≤ objective (x (i+1)) - objective c :=
      low.2 ⟨_,mem,eq.symm⟩
    have mon : objective (x (i+1)) ≤ objective (x 0) := R.antitone (Nat.zero_le _)
    linarith

/-- At a non-atom minimizer of a noncollinear hull, starts from which
no permitted run hits occur arbitrarily close to the minimizer. -/
theorem near_failure (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) (hout : c ∉ A)
    (many : ¬ OnOneLine (convexHull ℝ A) c) {ε : ℝ} (ep : 0 < ε) :
    ∃ z ∈ convexHull ℝ A, z ≠ c ∧ ‖z-c‖ < ε ∧
      ∀ (x v : ℕ → E) (t : ℕ → ℝ), Run A objective derivative x v t →
        x 0 = z → ∀ i, x i ≠ c := by
  obtain ⟨D,hD,hd⟩ := finite_diameter fin
  have P := problem (convex_convexHull ℝ A) hc opt hD hd
  obtain ⟨η,pos,low⟩ := pair_minimum fin P hout
  obtain ⟨y,hy,yc,away⟩ := avoid_atoms fin many
  let z := fun u : ℝ ↦ (1-u) • c + u • y
  have at0 : z 0 = c := by simp [z]
  have ct : Continuous z := by unfold z; fun_prop
  have cv : Continuous (fun u ↦ objective (z u)) := ct.norm.pow 2
  obtain ⟨δ,pd,hδ⟩ := Metric.continuousAt_iff.mp
    (ct.continuousAt (x := 0)) ε ep
  obtain ⟨γ,pg,hγ⟩ := Metric.continuousAt_iff.mp
    (cv.continuousAt (x := 0)) η pos
  obtain ⟨u,pu,hu⟩ := exists_between (lt_min zero_lt_one (lt_min pd pg))
  have dist0 : dist u 0 = u := by simp [abs_of_pos pu]
  have dist1 := hδ (show dist u 0 < δ by rw [dist0]; exact (lt_min_iff.mp (lt_min_iff.mp hu).2).1)
  rw [at0,dist_eq_norm] at dist1
  have hsmall := hγ (show dist u 0 < γ by rw [dist0]; exact (lt_min_iff.mp (lt_min_iff.mp hu).2).2)
  change dist (objective (z u)) (objective (z 0)) < η at hsmall
  rw [at0,Real.dist_eq] at hsmall
  have eq : z u - c = u • (y-c) := by unfold z; module
  have ne : z u ≠ c := sub_ne_zero.mp (eq.symm ▸ smul_ne_zero pu.ne' (sub_ne_zero.mpr yc))
  refine ⟨z u,convex_convexHull ℝ A hc hy (sub_nonneg.mpr (lt_min_iff.mp hu).1.le)
    pu.le (sub_add_cancel _ _),ne,dist1,?_⟩
  intro x v t R start j hit
  have ex : ∃ i, x i = c := ⟨j,hit⟩
  classical
  have first : FirstHit x c (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hi ↦ Nat.find_min ex hi⟩
  obtain ⟨_,w,hw,k,_,hx⟩ := direct_near P R hout low
    (by rw [start]; exact (le_abs_self _).trans_lt hsmall) (by rwa [start]) first
  rw [start,ray] at hx
  have ev : u • (y-c) = k • (c-w) := by rw [← eq,hx,add_sub_cancel_left]
  apply away w hw (k/u)
  rw [div_eq_inv_mul,mul_smul,← ev,inv_smul_smul₀ pu.ne']


/-- On a line the oracle always chooses a point across the optimum or the optimum itself. -/
theorem one_step_on_line (P : Problem (convexHull ℝ A) objective derivative c 2 2 D)
    (line : OnOneLine (convexHull ℝ A) c) (R : Run A objective derivative x v t) :
    x 1 = c := by
  by_cases hit : x 0 = c
  · exact P.stays R.on_hull (P.unique (by norm_num)) (by decide : 0 ≤ 1) hit
  have hc : c ∈ convexHull ℝ A := P.atom
  obtain ⟨r,ev⟩ := line _ R.start hit _ (R.atom_mem 0)
  have g : 0 < derivative (x 0) (x 0-c) := by
    have h := P.lower (x 0) R.on_hull.start c P.feasible
    rw [← neg_sub (x 0) c, map_neg, norm_neg] at h
    linarith only [h, P.optimal _ R.on_hull.start, sq_pos_of_pos (norm_sub_pos_iff.mpr hit)]
  have m : derivative (x 0) (v 0-c) ≤ 0 := by
    rw [map_sub]
    exact sub_nonpos.mpr (R.on_hull.oracle 0 c hc)
  rw [ev,map_smul,smul_eq_mul] at m
  have nr : r ≤ 0 := le_of_not_gt (fun pos ↦ m.not_gt (mul_pos pos g))
  have d : 0 < 1-r := by linarith
  let s := 1/(1-r)
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨(div_pos zero_lt_one d).le, (div_le_one d).mpr (by linarith)⟩
  have e : (1-s) • x 0 + s • v 0 = c := by
    apply sub_eq_zero.mp
    calc
      _ = (1-s) • (x 0-c) + s • (v 0-c) := by module
      _ = (1-s+s*r) • (x 0-c) := by rw [ev,smul_smul,add_smul]
      _ = 0 := by rw [show 1-s+s*r = 0 by unfold s; field_simp; ring,zero_smul]
  have good := R.search 0 s hs
  rw [e] at good
  exact P.unique (by norm_num) _ (R.on_hull.feasible 1)
    (le_antisymm good (P.optimal _ (R.on_hull.feasible 1)))

/-- Complete classification for the squared norm with the actual extreme points
as atoms, even when the finite generating set is redundant. -/
theorem pointwise_iff (fin : A.Finite) (hc : c ∈ convexHull ℝ A)
    (opt : IsMinOn objective (convexHull ℝ A) c) :
    let V := (convexHull ℝ A).extremePoints ℝ
    (∀ (x v : ℕ → E) (t : ℕ → ℝ), Run V objective derivative x v t →
      ∃ T : ℕ, x T = c) ↔ c ∈ V ∨ OnOneLine (convexHull ℝ A) c := by
  let V := (convexHull ℝ A).extremePoints ℝ
  have hf : V.Finite := fin.subset extremePoints_convexHull_subset
  have he : convexHull ℝ V = convexHull ℝ A := vertex_hull fin
  have mc : c ∈ convexHull ℝ V := by rwa [he]
  have op : IsMinOn objective (convexHull ℝ V) c := by rwa [he]
  constructor
  · intro all
    by_contra! no
    have many : ¬ OnOneLine (convexHull ℝ V) c := by rw [he]; exact no.2
    obtain ⟨z,hz,_,_,bad⟩ := near_failure hf mc op no.1 many zero_lt_one
    obtain ⟨x,v,t,R,start⟩ := run_exists hf hz
    obtain ⟨T,endp⟩ := all x v t R
    exact bad x v t R start T endp
  · intro why x v t run
    rcases why with vert|line
    · have dich := (polytope_dichotomy fin hc opt).2
      have dg : (fun p : E ↦ (fderiv ℝ objective p).toLinearMap) = derivative :=
        funext fderiv_objective
      rw [dg] at dich
      obtain ⟨_,D,H,C,q,_,_,_,_,_,_,claim⟩ := dich.resolve_right (fun e ↦ e.1 vert)
      obtain ⟨T,ht,_⟩ := (claim x v t run).1
      exact ⟨T,ht.1⟩
    · obtain ⟨D,hd,bd⟩ := finite_diameter hf
      have P := problem (convex_convexHull ℝ V) mc op hd bd
      exact ⟨1, one_step_on_line P (by rwa [he]) run⟩

end FW.Quadratic
end
