import PseudoRiemannian.Matter.EnergyConditions.ClassicalRadialLength
import PseudoRiemannian.Matter.EnergyConditions.ClassicalTangentCauchy

/-! # Proper time for a tangent-bundle metric -/

namespace PseudoRiemannian.Penrose.C4Metric

open Bundle Set
open scoped ContDiff Manifold Interval

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M) {γ : ℝ → M} {a b : ℝ}

/-- The proper time density of a timelike curve, computed in its tangent fibre. -/
noncomputable def properSpeed (γ : ℝ → M) (t : ℝ) : ℝ :=
  let u := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  Real.sqrt (-g.form (γ t) u u)

/-- The velocity section of a C¹ curve is continuous, so evaluating the
metric twice on that section gives a continuous proper time density. -/
theorem properSpeed_continuousAt {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    ContinuousAt (g.properSpeed γ) t := by
  let X (s : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨s, (1 : ℝ)⟩
  let u (s : ℝ) := mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  have hX : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.tangent 𝓘(ℝ, ℝ)) 0 X t :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (c := (1 : ℝ)))
  have hu : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.tangent I) 0
      (fun s => (⟨γ s, u s⟩ : TangentBundle I M)) t :=
    (hγ.contMDiffAt_tangentMap (X := X t) (by simp)).comp t hX
  have hψ := (g.smooth.contMDiffAt.of_le (by simp : 0 ≤ (4 : WithTop ℕ∞))).comp t
    (hγ.of_le (by simp))
  have h : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod I 𝓘(ℝ)) 0
      (fun s => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ s)
        (g.form (γ s) (u s) (u s))) t :=
    hψ.clm_bundle_apply₂ (F₁ := V) (F₂ := V) hu hu
  rw [contMDiffAt_totalSpace_iff] at h
  exact h.2.continuousAt.neg.sqrt

theorem properSpeed_continuousOn (W : g.TimeOrientation)
    (h : ∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) :
    ContinuousOn (g.properSpeed γ) (Icc a b) :=
  fun t ht => (g.properSpeed_continuousAt (h t ht).1).continuousWithinAt

/-- In a single chart the intrinsic proper time integral coincides with
the integral used in the radial comparison theorem. -/
theorem integral_properSpeed_eq (hg : LorentzSignature g.form) (W : g.TimeOrientation)
    (h : ∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) (hab : a ≤ b) (i : M)
    (hc : MapsTo γ (Icc a b) (chartAt V i).source) :
    (∫ t in a..b, g.properSpeed γ t) =
      (g.canonicalSpacetimeAtlas hg W).properTime i (chartAt V i ∘ γ) a b := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  let e := chartAt V i
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : γ t ∈ e.source := hc ht
  have hd := (contMDiffAt_of_mem_maximalAtlas he hs).mdifferentiableAt (by simp)
  have hv : coordinateLift e (e (γ t)) (deriv (e ∘ γ) t) =
      mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
    have hv' : deriv (e ∘ γ) t = mfderiv 𝓘(ℝ, ℝ) I (e ∘ γ) t (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hv', mfderiv_comp t hd ((h t ht).1.mdifferentiableAt (by simp))]
    exact coordinateLift_chart_mfderiv e he hs _
  change g.properSpeed γ t =
    Real.sqrt (-(g.chart e he).inner (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t))
  erw [g.chart_inner, hv, e.left_inv hs]
  rfl

end PseudoRiemannian.Penrose.C4Metric
