import PseudoRiemannian.Matter.EnergyConditions.PenroseTube
import PseudoRiemannian.Basic.Diffeomorphism.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-! # Smooth coordinates on a tube from nonsingular coordinate jets -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)

theorem tube_jacobian {f : V → V} {x : V} (hf : DifferentiableAt ℝ f x) :
    jacobian f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      (x := f x)
    unfold jacobian partialDeriv
    exact congrArg (fun m : V →L[ℝ] ℝ => m (Pi.single j 1)) (h.comp x hf.hasFDerivAt).fderiv

/-- A nonsingular coordinate Jacobian gives the linear equivalence needed
by the inverse function theorem. -/
theorem linear_equiv_of_jacobian {f : V → V} {x : V} (hf : DifferentiableAt ℝ f x)
    (hj : (jacobian f x).det ≠ 0) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt f (L : V →L[ℝ] V) x := by
  rw [tube_jacobian hf, LinearMap.det_toMatrix'] at hj
  let L := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hj)).toContinuousLinearEquiv
  have he : (L : V →L[ℝ] V) = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro y
    exact LinearMap.equivOfIsUnitDet_apply _ y
  exact ⟨L, he.symm ▸ hf.hasFDerivAt⟩

theorem exists_nonsingular_neighbourhood {f : V → V} {U K : Set V}
    (ho : IsOpen U) (hs : K ⊆ U) (hf : ContDiffOn ℝ 3 f U)
    (hj : ∀ x ∈ K, (jacobian f x).det ≠ 0) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ x ∈ W, (jacobian f x).det ≠ 0 := by
  let W := interior {x | x ∈ U ∧ (jacobian f x).det ≠ 0}
  refine ⟨W,isOpen_interior,?_,fun _ hx => (interior_subset hx).1,
    fun _ hx => (interior_subset hx).2⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have hd (y) (hy : y ∈ U) := hf.contDiffAt (ho.mem_nhds hy)
  have hdet (y) (hy : y ∈ U) : (jacobian f y).det = (fderiv ℝ f y).det := by
    rw [tube_jacobian ((hd y hy).differentiableAt (by norm_num)), LinearMap.det_toMatrix']
  have hcont : ContinuousAt (fun y => (fderiv ℝ f y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hd x (hs hx)).continuousAt_fderiv (by norm_num))
  have hn : (fderiv ℝ f x).det ≠ 0 := by rw [← hdet x (hs hx)]; exact hj x hx
  filter_upwards [ho.mem_nhds (hs hx), hcont.eventually_ne hn] with y hy hy'
  exact ⟨hy, (hdet y hy).symm ▸ hy'⟩

theorem exists_smooth_tube {f : V → V} {U K : Set V} (ho : IsOpen U) (hs : K ⊆ U)
    (hk : IsCompact K) (hi : InjOn f K) (hf : ContDiffOn ℝ 3 f U)
    (hj : ∀ x ∈ U, (jacobian f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph V V, K ⊆ e.source ∧ e.source ⊆ U ∧
      ⇑e = f ∧ ContDiffOn ℝ 3 e.symm e.target := by
  have hd (x) (hx : x ∈ U) := hf.contDiffAt (ho.mem_nhds hx)
  have hl : IsLocalHomeomorphOn f K := by
    intro x hx
    have h := hd x (hs hx)
    obtain ⟨L,hL⟩ := linear_equiv_of_jacobian (h.differentiableAt (by norm_num)) (hj x (hs hx))
    have hn : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
    exact ⟨h.toOpenPartialHomeomorph f hL hn, h.mem_toOpenPartialHomeomorph_source hL hn, rfl⟩
  obtain ⟨e,hke,heu,he⟩ := exists_compact_tube hk hi hl (ho.mem_nhdsSet.mpr hs)
  subst f
  refine ⟨e,hke,heu,rfl,?_⟩
  intro y hy
  have hx := heu (e.map_target hy)
  obtain ⟨L,hL⟩ := linear_equiv_of_jacobian ((hd _ hx).differentiableAt (by norm_num)) (hj _ hx)
  exact (e.contDiffAt_symm hy hL (hd _ hx)).contDiffWithinAt

end PseudoRiemannian.Penrose
