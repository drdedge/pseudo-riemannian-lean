import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSpliceFrames

/-! # Alignment of independently chosen Fermi frames -/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => Matrix (Fin 4) (Fin 4) ℝ

namespace FermiJet

variable {g : MetricField 4}

private theorem contraction (E D : B) (i j : Fin 4) :
    (-(Eᵀ * (D * E))) i j =
      -(∑ b, ∑ d, E b i * E d j * D b d) := by
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply neg_inj.mpr
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

private theorem change_connection (F : FermiJet g) (C : B)
    {t : ℝ} (ht : t ∈ F.I) (a i j : Fin 4) :
    (Cᵀ * (Matrix.of (F.H t a) * C)) i j =
      -(∑ b, ∑ d, (F.E t * C) b i * (F.E t * C) d j * g.christoffel a b d (F.c t)) := by
  let D : B := Matrix.of fun b d => g.christoffel a b d (F.c t)
  have h : Matrix.of (F.H t a) = -((F.E t)ᵀ * (D * F.E t)) := by
    ext u v
    rw [contraction]
    exact F.connection t ht a u v
  rw [h, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc D]
  exact contraction (F.E t * C) D i j

/-- A constant change of frame fixing column zero preserves the velocity
and parallel equations, and transforms both lower indices of the jet. -/
noncomputable def changeFrame (F : FermiJet g) (C : B)
    (hd : C.det ≠ 0) (h0 : ∀ i, C i 0 = if i = 0 then 1 else 0) : FermiJet g where
  I := F.I
  isOpen_I := F.isOpen_I
  c := F.c
  inside := F.inside
  E := fun t => F.E t * C
  H := fun t a i j => (Cᵀ * (Matrix.of (F.H t a) * C)) i j
  regular_c := F.regular_c
  regular_E := by
    intro a j
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun b _ => (F.regular_E a b).mul contDiffOn_const
  regular_H := by
    intro a i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun b _ => contDiffOn_const.mul
      (ContDiffOn.sum fun d _ => (F.regular_H a b d).mul contDiffOn_const)
  basis := by
    intro t ht
    rw [Matrix.det_mul]
    exact mul_ne_zero (F.basis _ ht) hd
  velocity := by
    intro t ht a
    simpa [Matrix.mul_apply, h0] using F.velocity t ht a
  parallelFrame := by
    intro t ht a j
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (F.parallelFrame t ht a k).mul_const (C k j))
    simpa [Matrix.mul_apply, h0] using h
  connection := fun _ ht => change_connection F C ht

/-- Specify the transported frame at a single time. -/
theorem exists_frame_at (F : FermiJet g) {r : ℝ} (hr : r ∈ F.I)
    (D : B) (hd : D.det ≠ 0) (h0 : D.col 0 = (F.E r).col 0) :
    ∃ G : FermiJet g, G.c = F.c ∧ G.I = F.I ∧ G.E r = D := by
  let C := (F.E r)⁻¹ * D
  have he : F.E r * C = D := by
    unfold C
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis r hr)),
      Matrix.one_mul]
  have hc : C.det ≠ 0 := by
    rw [← he,Matrix.det_mul] at hd
    intro hz
    exact hd (by rw [hz, mul_zero])
  have hv : C.col 0 = (1 : B).col 0 := by
    have hi : Function.Injective (F.E r).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr (F.basis r hr)
    apply hi
    change (F.E r * C).col 0 = (F.E r * 1).col 0
    rw [he, Matrix.mul_one, h0]
  have hh (i : Fin 4) : C i 0 = if i = 0 then 1 else 0 :=
    (congrFun hv i).trans Matrix.one_apply
  exact ⟨F.changeFrame C hc hh, rfl, rfl, he⟩

end FermiJet

namespace SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {γ : ℝ → M} {i j : ι} {a b r : ℝ}

private theorem RepresentsJet.col_zero {F : FermiJet (A.atlas.chart i)}
    (hf : A.RepresentsJet i F γ (Icc a b)) (hab : a < b) (hr : r ∈ Icc a b)
    (hc : DifferentiableAt ℝ (A.coord i ∘ γ) r) :
    (F.E r).col 0 = deriv (A.coord i ∘ γ) r := by
  have hv : HasDerivAt F.c ((F.E r).col 0) r :=
    hasDerivAt_pi.mpr (fun d => F.velocity r (hf.1 hr) d)
  exact ((uniqueDiffOn_Icc hab r hr).eq_deriv _ hc.hasDerivAt.hasDerivWithinAt
    (hv.hasDerivWithinAt.congr (fun s hs => (hf.2.2 hs).symm) (hf.2.2 hr).symm)).symm

private theorem align_next {F : FermiJet (A.atlas.chart i)} {G : FermiJet (A.atlas.chart j)}
    (hf : A.RepresentsJet i F γ (Icc a b)) (hg : A.RepresentsJet j G γ (Icc a b))
    (hab : a < b) (hγ : A.NullArc γ a b) (hr : r ∈ Icc a b) :
    ∃ H : FermiJet (A.atlas.chart j), H.c = G.c ∧ H.I = G.I ∧
      F.E r = A.tangentJacobian j i (γ r) * H.E r := by
  have h := hγ r hr
  have hi := hf.2.1 hr
  have hj := hg.2.1 hr
  have hc := (h.2 _ hi).1.differentiableAt (by norm_num)
  have hd := (h.2 _ hj).1.differentiableAt (by norm_num)
  let D := A.tangentJacobian i j (γ r) * F.E r
  have hn : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_mul]
    exact mul_ne_zero (A.tangentJacobian_det_ne_zero hi hj) (F.basis _ (hf.1 hr))
  have hv : D.col 0 = (G.E r).col 0 := by
    change A.tangentJacobian i j (γ r) *ᵥ (F.E r).col 0 = _
    rw [hf.col_zero hab hr hc, hg.col_zero hab hr hd]
    exact A.tangentJacobian_velocity h.1 hi hj hc hd
  obtain ⟨H,hc',hI,he⟩ := G.exists_frame_at (hg.1 hr) D hn hv
  refine ⟨H,hc',hI,?_⟩
  rw [he]
  unfold D
  rw [← Matrix.mul_assoc, A.tangentJacobian_comp hi hj hi,
    A.tangentJacobian_self hi, Matrix.one_mul]

/-- Adjacent local jets can be selected independently. Choose a frame
once and propagate it by changing each subsequent jet by a constant matrix. -/
theorem exists_splicedTube_of_jets [T2Space M] (c : ℕ → ι)
    (F : ∀ k, FermiJet (A.atlas.chart (c k))) {T : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMono u) (hn : 0 < n) (h0 : u 0 = 0) (hT : u n = T)
    (hγ : A.NullArc γ 0 T) (hi : InjOn γ (Icc 0 T))
    (hf : ∀ k < n, let K := Icc (u k) (u (k+1))
      A.RepresentsJet (c k) (F k) γ K ∧ A.RepresentsJet (c (k+1)) (F (k+1)) γ K) :
    ∃ e, A.SplicedTube γ T e ∧ A.RegularAxis T e := by
  classical
  let S (k : ℕ) := {H : FermiJet (A.atlas.chart (c k)) // H.c = (F k).c ∧ H.I = (F k).I}
  have rep (k : ℕ) (G : S k) (K : Set ℝ) (h : A.RepresentsJet (c k) (F k) γ K) :
      A.RepresentsJet (c k) G.val γ K := by
    unfold RepresentsJet
    rw [G.property.1, G.property.2]
    exact h
  have step (k : ℕ) (G : S k) : ∃ H : S (k+1), k < n →
      G.val.E (u k) = A.tangentJacobian (c (k+1)) (c k) (γ (u k)) * H.val.E (u k) := by
    by_cases hk : k < n
    · have hr := hu (Nat.lt_succ_self k)
      have hg : A.NullArc γ (u k) (u (k+1)) := fun s hs =>
        hγ s ⟨h0.ge.trans ((hu.monotone (Nat.zero_le k)).trans hs.1),
          hs.2.trans ((hu.monotone hk).trans hT.le)⟩
      obtain ⟨H,hc,hI,he⟩ := align_next (rep k G _ (hf k hk).1) (hf k hk).2 hr hg
        (left_mem_Icc.mpr hr.le)
      exact ⟨⟨H,hc,hI⟩,fun _ => he⟩
    · exact ⟨⟨F (k+1),rfl,rfl⟩,fun h => (hk h).elim⟩
  choose next hnext using step
  let G : ∀ k, S k := Nat.rec (motive := S) ⟨F 0,rfl,rfl⟩ next
  refine exists_splicedTube_of_switches c (fun k => (G k).val) hu hn h0 hT hγ hi ?_
  intro k hk
  exact ⟨rep k (G k) _ (hf k hk).1, rep (k+1) (G (k+1)) _ (hf k hk).2, u k,
    left_mem_Icc.mpr (hu (Nat.lt_succ_self k)).le, hnext k (G k) hk⟩

end SpacetimeAtlas
end PseudoRiemannian.Penrose
