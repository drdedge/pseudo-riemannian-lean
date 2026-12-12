import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleExpansion
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport

/-! # Ambient chart covariance of the expansion on a fixed surface patch -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {g g' : MetricField 4} {p k p' k' : B → V} {u : B}

private theorem patchCoefficient (g : MetricField 4) (p k : B → V) (u : B) (i : Fin 2)
    (c : ℝ → V) (hc : c 0 = p u) (hvel : ∀ μ, curveVel c μ 0 = patchTangent p u i μ) :
    parallelCoeff g c 0 *ᵥ k u =
      fderiv ℝ k u (Pi.single i 1) - patchDerivative g p k u i := by
  ext ρ
  simp only [parallelCoeff, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul, hc, hvel, patchDerivative, Pi.sub_apply,
    sub_add_eq_sub_sub, sub_self, zero_sub]
  apply neg_inj.mpr
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => by ring

/-- On a fixed parametrization the pullback covariant derivative transforms
as a tangent vector under ambient chart transitions. -/
theorem patchDerivative_changeChart (φ : ChartTransition g g')
    (hg' : g'.IsSmooth 1) (hx : p u ∈ φ.overlap)
    (hp : DifferentiableAt ℝ p u) (hk : DifferentiableAt ℝ k u)
    (hp' : DifferentiableAt ℝ p' u) (hk' : DifferentiableAt ℝ k' u)
    (hc : p' =ᶠ[𝓝 u] φ.toFun ∘ p)
    (hw : k' =ᶠ[𝓝 u] fun y => jacobian φ.toFun (p y) *ᵥ k y)
    (i : Fin 2) :
    patchDerivative g' p' k' u i =
      jacobian φ.toFun (p u) *ᵥ patchDerivative g p k u i := by
  let l (r : ℝ) : B := u + r • Pi.single i 1
  have hl : l 0 = u := by simp [l]
  have hld : HasDerivAt l (Pi.single i 1) 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single i (1 : ℝ) : B)).const_add u)
  have hlT : Tendsto l (𝓝 0) (𝓝 (l 0)) := hld.continuousAt
  rw [hl] at hlT
  let c := p ∘ l
  let d := p' ∘ l
  let w := k ∘ l
  let w' := k' ∘ l
  have hL {f : B → V} (h : DifferentiableAt ℝ f u) :
      HasDerivAt (f ∘ l) (fderiv ℝ f u (Pi.single i 1)) 0 := by
    have h' : DifferentiableAt ℝ f (l 0) := hl.symm ▸ h
    simpa only [hl] using h'.hasFDerivAt.comp_hasDerivAt 0 hld
  have hp₀ := hL hp
  have hp'₀ := hL hp'
  have hk₀ := hL hk
  have hk'₀ := hL hk'
  have he : d =ᶠ[𝓝 (0 : ℝ)] φ.toFun ∘ c :=
    hc.comp_tendsto hlT
  have hW : w' =ᶠ[𝓝 (0 : ℝ)] fun r => jacobian φ.toFun (c r) *ᵥ w r :=
    hw.comp_tendsto hlT
  have hvel (μ : Fin 4) : curveVel c μ 0 = patchTangent p u i μ :=
    (hasDerivAt_pi.mp hp₀ μ).deriv
  have hvel' (μ : Fin 4) : curveVel d μ 0 = patchTangent p' u i μ :=
    (hasDerivAt_pi.mp hp'₀ μ).deriv
  have hcs : c 0 = p u := by simp [c, hl]
  have hds : d 0 = p' u := by simp [d, hl]
  have hws : w 0 = k u := by simp [w, hl]
  have hw's : w' 0 = k' u := by simp [w', hl]
  have hcoef := patchCoefficient g p k u i c hcs hvel
  have hcoef' := patchCoefficient g' p' k' u i d hds hvel'
  have hinit : HasDerivAt w (parallelCoeff g c 0 *ᵥ w 0 + patchDerivative g p k u i) 0 := by
    rw [hws, hcoef, sub_add_cancel]
    exact hk₀
  have hx' : c 0 ∈ φ.overlap := hcs.symm ▸ hx
  have hD := covariant_change φ hg' hp₀.differentiableAt hx' he hinit
  have hEq := (hD.congr_of_eventuallyEq hW).unique hk'₀
  have hky : jacobian φ.toFun (c 0) *ᵥ w 0 = k' u := by
    rw [← hw's]
    exact hW.eq_of_nhds.symm
  have hcl : (p ∘ l) 0 = p u := hcs
  rw [hky, hcoef', hcl] at hEq
  let D := patchDerivative g' p' k' u i
  let K : V := fderiv ℝ k' u (Pi.single i 1)
  let P := jacobian φ.toFun (p u) *ᵥ patchDerivative g p k u i
  change D = P
  change K - D + P = K at hEq
  have hcanc : D + (K - D) = K := by rw [add_comm D, sub_add_cancel]
  have hsum : K + P = K + D := calc
    K + P = D + (K - D + P) := by rw [← add_assoc, hcanc]
    _ = D + K := congrArg (D + ·) hEq
    _ = K + D := add_comm D K
  exact (add_left_cancel hsum).symm

/-- The surface expansion is independent of the ambient chart on a fixed
parametrization, including for patch directions that have been relabelled
before choosing the corresponding field. -/
theorem patchExpansion_changeChart (φ : ChartTransition g g')
    (hg' : g'.IsSmooth 1) (hx : p u ∈ φ.overlap)
    (hp : DifferentiableAt ℝ p u) (hk : DifferentiableAt ℝ k u)
    (hp' : DifferentiableAt ℝ p' u) (hk' : DifferentiableAt ℝ k' u)
    (hc : p' =ᶠ[𝓝 u] φ.toFun ∘ p)
    (hw : k' =ᶠ[𝓝 u] fun y => jacobian φ.toFun (p y) *ᵥ k y) :
    patchExpansion g' p' k' u = patchExpansion g p k u := by
  let J := jacobian φ.toFun (p u)
  have hEq : p' u = φ.toFun (p u) := hc.eq_of_nhds
  have ht (i : Fin 2) : patchTangent p' u i = J *ᵥ patchTangent p u i := by
    let l (t : ℝ) : B := u + t • Pi.single i 1
    have hld : HasDerivAt l (Pi.single i 1) 0 := by
      simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const
        (Pi.single i (1 : ℝ) : B)).const_add u)
    have hl : l 0 = u := by simp [l]
    have hlT : Tendsto l (𝓝 0) (𝓝 (l 0)) := hld.continuousAt
    rw [hl] at hlT
    have hL {f : B → V} (h : DifferentiableAt ℝ f u) :
        HasDerivAt (f ∘ l) (patchTangent f u i) 0 := by
      have h' : DifferentiableAt ℝ f (l 0) := hl.symm ▸ h
      simpa only [hl, patchTangent] using h'.hasFDerivAt.comp_hasDerivAt 0 hld
    have hcomp : p' ∘ l =ᶠ[𝓝 (0 : ℝ)] φ.toFun ∘ (p ∘ l) :=
      hc.comp_tendsto hlT
    have hx₀ : (p ∘ l) 0 ∈ φ.overlap := by simpa [hl] using hx
    ext μ
    have h₀ := φ.chartVelocity (hL hp).differentiableAt hx₀ hcomp μ
    have hs (ν : Fin 4) : curveVel (p ∘ l) ν 0 = patchTangent p u i ν :=
      (hasDerivAt_pi.mp (hL hp) ν).deriv
    have hs' : curveVel (p' ∘ l) μ 0 = patchTangent p' u i μ :=
      (hasDerivAt_pi.mp (hL hp') μ).deriv
    change patchTangent p' u i μ = ∑ ν, J μ ν * patchTangent p u i ν
    simpa only [hs', hs, Function.comp_apply, hl, J] using h₀
  have hd (i : Fin 2) : patchDerivative g' p' k' u i = J *ᵥ patchDerivative g p k u i :=
    patchDerivative_changeChart φ hg' hx hp hk hp' hk' hc hw i
  unfold patchExpansion
  simp only [hEq, ht, hd, show ∀ a b, g'.inner (φ.toFun (p u)) (J *ᵥ a) (J *ᵥ b) =
    g.inner (p u) a b from SplitAtlas.inner_mulVec_transition φ hx]

/-- A continuous sheet that agrees pointwise with one of two distinct
continuous sheets agrees locally with its choice at the centre. -/
theorem eventually_matching_sheet {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {u : Y} {a b c : Y → Z} (ha : ContinuousAt a u)
    (hb : ContinuousAt b u) (hc : ContinuousAt c u) (hab : a u ≠ b u)
    (h : ∀ᶠ y in 𝓝 u, c y = a y ∨ c y = b y) :
    (c =ᶠ[𝓝 u] a) ∨ (c =ᶠ[𝓝 u] b) := by
  rcases h.self_of_nhds with h₀ | h₀
  · left
    have hne : c u ≠ b u := fun hcb => hab (h₀.symm.trans hcb)
    filter_upwards [h, (hc.ne_iff_eventually_ne hb).mp hne] with y hy hn
    exact hy.resolve_right hn
  · right
    have hne : c u ≠ a u := fun hca => hab (hca.symm.trans h₀)
    filter_upwards [h, (hc.ne_iff_eventually_ne ha).mp hne] with y hy hn
    exact hy.resolve_left hn

end PseudoRiemannian.Penrose
