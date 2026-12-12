import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTrace
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicReparam
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPair
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleCovariance

/-! # Expansion in the parameters of another centre

A single C¹ normal field expressed over a reference patch has continuous trace
near its centre. Identify that trace at neighbouring points by changing both
ambient chart and surface parameters. The matching is required as a germ
only at the point where the derivative is taken.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Set Filter Function
open scoped Topology ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S) {T : A.TimelikeField}

theorem param_ortho (s : S) (i j : Fin 2) :
    (A.atlas.chart (L.index s)).inner (L.param s (L.patch s s))
      (patchTangent (L.param s) (L.patch s s) i)
      (patchTangent (L.param s) (L.patch s s) j) = if i = j then 1 else 0 := by
  rw [L.param_apply (L.centre s)]
  exact L.orthonormal s i j

theorem paramGram_near (s : S) :
    ∀ᶠ t in 𝓝 s, patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s t) ≠ 0 := by
  have hm : L.param s (L.patch s s) ∈ (A.atlas.chart (L.index s)).domain := by
    rw [L.param_apply (L.centre s)]
    exact A.coord_mem_domain (L.inside s (L.centre s))
  have hc := continuousAt_patchGramDet (fun i j => (A.atlas.smooth_chart (L.index s) i j).of_le (by norm_num)) (L.param_smooth (L.centre s)) hm
  have h0 : patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s s) ≠ 0 := by
    simp [patchGramDet, L.param_ortho s]
  exact ((L.patch s).continuousAt (L.centre s)).tendsto.eventually (hc.eventually_ne h0)

namespace NormalGerms

variable {L} (N : L.NormalGerms)

/-- Reference trace, evaluated at a possibly different surface point. -/
noncomputable def traceIn (s : S) (b : Bool) (t : S) : ℝ :=
  patchExpansion (A.atlas.chart (L.index s)) (L.param s)
    (N.field s b ∘ (L.patch s).symm) (L.patch s t)

private theorem derivative_centre (s : S) (b : Bool) (i : Fin 2) :
    patchDerivative (A.atlas.chart (L.index s)) (L.param s)
      (N.field s b ∘ (L.patch s).symm) (L.patch s s) i = N.along (s,b) i := by
  have hd : DifferentiableAt ℝ (N.field s b ∘ (L.patch s).symm) (L.patch s s) :=
    differentiableAt_pi.mpr (N.diff s b)
  ext ρ
  unfold patchDerivative
  rw [fderiv_pi (differentiableAt_pi.mp hd), L.param_apply (L.centre s)]
  simp only [Function.comp_apply, (L.patch s).left_inv (L.centre s)]
  rfl

theorem traceIn_centre (s : S) (b : Bool) : N.traceIn s b s = N.expansion (s,b) := by
  unfold traceIn
  rw [patchExpansion_eq_trace _ _ _ (L.param_ortho s)]
  simp only [N.derivative_centre, L.param_apply (L.centre s)]
  rfl

theorem traceIn_change {s t : S} {b c : Bool}
    (hs : t ∈ (L.patch s).source)
    (hd : patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s t) ≠ 0)
    (hk : DifferentiableAt ℝ (N.field s b ∘ (L.patch s).symm) (L.patch s t))
    (he : (N.field t c ∘ (L.patch t).symm) ∘ L.reparam s t =ᶠ[𝓝 (L.patch s t)]
      fun y => jacobian (A.atlas.transition (L.index s) (L.index t)).toFun
        (L.param s y) *ᵥ (N.field s b ∘ (L.patch s).symm) y) :
    N.traceIn s b t = N.expansion (t,c) := by
  let φ := A.atlas.transition (L.index s) (L.index t)
  have hx : L.param s (L.patch s t) ∈ φ.overlap := by
    rw [L.param_apply hs]
    exact A.overlap _ _ _ (L.inside s hs) (L.inside t (L.centre t))
  have hp := (L.param_smooth hs).differentiableAt (by norm_num)
  have hq := (L.param_smooth (L.centre t)).differentiableAt (by norm_num)
  have hr := (L.reparam_smooth hs).differentiableAt (by norm_num)
  have hv := L.reparam_apply t hs
  have hl : DifferentiableAt ℝ (N.field t c ∘ (L.patch t).symm) (L.patch t t) :=
    differentiableAt_pi.mpr (N.diff t c)
  have hq' := hq
  have hl' := hl
  rw [← hv] at hq' hl'
  have hp' := hq'.comp (L.patch s t) hr
  have hk' := hl'.comp (L.patch s t) hr
  have hdet := patchGramDet_changeChart φ hx hp hp' (L.reparam_germ hs)
  have htr := patchExpansion_changeChart φ
    (fun i j => (A.atlas.smooth_chart (L.index t) i j).of_le (by norm_num)) hx hp hk hp' hk' (L.reparam_germ hs) he
  exact htr.symm.trans ((patchExpansion_reparam hr hv hq hl
    (EventuallyEq.refl _ _) (EventuallyEq.refl _ _) (hdet.trans_ne hd) (L.param_ortho t)).trans
    (N.traceIn_centre t c))

theorem traceIn_continuous {s t : S} {b : Bool} (hs : t ∈ (L.patch s).source)
    (hd : patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s t) ≠ 0)
    (hk : ContDiffAt ℝ 1 (N.field s b ∘ (L.patch s).symm) (L.patch s t)) :
    ContinuousAt (N.traceIn s b) t := by
  have hm : L.param s (L.patch s t) ∈ (A.atlas.chart (L.index s)).domain := by
    rw [L.param_apply hs]
    exact A.coord_mem_domain (L.inside s hs)
  exact (continuousAt_patchExpansion_of_det_ne
    (fun i j => (A.atlas.smooth_chart (L.index s) i j).of_le (by norm_num))
    (L.param_smooth hs) hk hm hd).comp ((L.patch s).continuousAt hs)

end NormalGerms
end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
