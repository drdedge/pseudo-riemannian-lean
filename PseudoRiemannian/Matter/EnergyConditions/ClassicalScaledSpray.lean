import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# Linearization of the rescaled geodesic endpoint map

The quotient of the short displacement by elapsed time tends to the
initial velocity. The same holds after differentiating in initial data,
by symmetry of the second derivative. Thus adjoining the base point
gives a map with derivative tending to the identity, even though the
unscaled endpoint map becomes singular at time zero.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "W" => (V × V)
private noncomputable def initialJacobian (G : ℝ × W → V) (z : W) (s : ℝ) : W →L[ℝ] V :=
  (fderiv ℝ G (s,z)).comp (ContinuousLinearMap.inr ℝ ℝ W)

private theorem initialJacobian_hasDerivAt {G : ℝ × W → V} {z : W}
    (hG : ContDiffAt ℝ 2 G (0,z))
    (hv : ∀ᶠ y in 𝓝 z, HasDerivAt (fun t => G (t,y)) y.2 0) :
    HasDerivAt (initialJacobian G z) (ContinuousLinearMap.snd ℝ V V) 0 := by
  let D := fderiv ℝ (fderiv ℝ G) (0,z)
  let R := ContinuousLinearMap.inr ℝ ℝ W
  let u : ℝ × W := (1,0)
  have hd : HasFDerivAt (fderiv ℝ G) D (0,z) :=
    ((hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt
  have htime (y : W) : HasDerivAt (fun s => (s,y)) u 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have he : (fun y => fderiv ℝ G (0,y) u) =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [hv, (continuousAt_const.prodMk continuousAt_id : ContinuousAt
      (fun y : W => ((0 : ℝ),y)) z).eventually (hG.eventually (by simp))] with y hy hy'
    exact (((hy'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      0 (htime y)).unique hy)
  let T := (ContinuousLinearMap.apply ℝ V u : ((ℝ × W) →L[ℝ] V) →L[ℝ] V)
  have hright : HasFDerivAt (fun y => fderiv ℝ G (0,y) u) (T.comp (D.comp R)) z :=
    T.hasFDerivAt.comp z (hd.comp z (hasFDerivAt_prodMk_right 0 z))
  have hsym := hG.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2)
  let S := (ContinuousLinearMap.compL ℝ W (ℝ × W) V).flip R
  have heq : S (D u) = ContinuousLinearMap.snd ℝ V V := by
    rw [← (hright.congr_of_eventuallyEq he.symm).unique hasFDerivAt_snd]
    exact ContinuousLinearMap.ext fun v => hsym.eq u (R v)
  rw [← heq]
  exact S.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 (htime z))

private theorem eventual_equiv {L : ℝ → W →L[ℝ] W}
    (h : Tendsto L (𝓝[>] 0) (𝓝 (ContinuousLinearMap.id ℝ W))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ e : W ≃L[ℝ] W, (e : W →L[ℝ] W) = L s := by
  have hd : (ContinuousLinearMap.id ℝ W).det ≠ 0 := by
    change LinearMap.det (LinearMap.id : W →ₗ[ℝ] W) ≠ 0
    simp
  filter_upwards [(ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp h).eventually_ne hd]
    with s hs
  have hunit : IsUnit (LinearMap.det (L s).toLinearMap) := isUnit_iff_ne_zero.mpr hs
  exact ⟨(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply hunit v⟩

/-- At every sufficiently small positive time, the map recording the
initial position and the mean velocity has invertible derivative. Only
the position equation of the spray at time zero enters this step. -/
theorem scaledEndpoint_regular {F : ℝ × (V × V) → V × V} {x : V}
    (hF : ContDiffAt ℝ 2 F (0,x,0)) (h0 : ∀ᶠ z in 𝓝 (x,(0 : V)), F (0,z) = z)
    (hvel : ∀ᶠ z in 𝓝 (x,(0 : V)), HasDerivAt (fun t => (F (t,z)).1) z.2 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ L : (V × V) ≃L[ℝ] (V × V),
      HasFDerivAt (fun z : V × V => (z.1,s⁻¹ • ((F (s,z)).1 - z.1)))
        (L : W →L[ℝ] W) (x,0) := by
  let z : W := (x,0)
  let G : ℝ × W → V := fun p => (F p).1
  let J := initialJacobian G z
  let π₁ := ContinuousLinearMap.fst ℝ V V
  let π₂ := ContinuousLinearMap.snd ℝ V V
  have hG : ContDiffAt ℝ 2 G (0,z) := hF.fst
  have hJ : HasDerivAt J π₂ 0 := initialJacobian_hasDerivAt hG hvel
  have hslice (s : ℝ) (hs : ContDiffAt ℝ 2 G (s,z)) :
      HasFDerivAt (fun y => G (s,y)) (J s) z :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
  have hJ0 : J 0 = π₁ := by
    have he : Prod.fst =ᶠ[𝓝 z] (fun y => G (0,y)) :=
      h0.mono fun _ h => (congrArg Prod.fst h).symm
    exact ((hslice 0 hG).congr_of_eventuallyEq he).unique hasFDerivAt_fst
  let P := (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := W) (F := V) (G := V) ℝ)
  have hL : Tendsto (fun s => π₁.prod (slope J 0 s)) (𝓝[>] 0)
      (𝓝 (ContinuousLinearMap.id ℝ W)) := by
    have ht : Tendsto (fun _ : ℝ => π₁) (𝓝[>] 0) (𝓝 π₁) := tendsto_const_nhds
    exact P.continuous.continuousAt.tendsto.comp
      (ht.prodMk_nhds (hasDerivAt_iff_tendsto_slope_left_right.mp hJ).2)
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 G (s,z) :=
    ((continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun s : ℝ => (s,z)) 0).eventually (hG.eventually (by simp))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [eventual_equiv hL, he] with s hs hGs
  obtain ⟨e,he⟩ := hs
  refine ⟨e,?_⟩
  rw [he, slope_def_module, sub_zero, hJ0]
  have hp : HasFDerivAt Prod.fst π₁ z := hasFDerivAt_fst
  exact hp.prodMk (((hslice s hGs).sub hp).const_smul s⁻¹)


/-- Rescaling affine time multiplies velocity by s and acceleration by
s². The position of a spray solution still satisfies the geodesic
equation at the rescaled time. -/
theorem spray_rescale_geodesic {g : MetricField 4} {f : ℝ → V × V} {s r : ℝ}
    (hd : ∀ᶠ t in 𝓝 (s*r), HasDerivAt f (chartSpray g (f t)) t) :
    g.IsGeodesicAt (fun u => (f (s*u)).1) r := by
  let c := fun u => (f (s*u)).1
  let v := fun u => s • (f (s*u)).2
  have hscale (t : ℝ) : HasDerivAt (fun u => s*u) s t := by
    simpa using (hasDerivAt_id' t).const_mul s
  have hvel (j : Fin 4) : curveVel c j =ᶠ[𝓝 r] fun t => v t j := by
    filter_upwards [(hscale r).continuousAt.eventually hd] with t ht
    have h : HasDerivAt c (v t) t :=
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (ht.scomp t (hscale t))
    exact (hasDerivAt_pi.mp h j).deriv
  have hv : HasDerivAt v (s • (s • (chartSpray g (f (s*r))).2)) r :=
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt r
      (hd.self_of_nhds.scomp r (hscale r))).const_smul s
  intro i
  have hacc : curveAcc c i r = (s • (s • (chartSpray g (f (s*r))).2)) i := by
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]
    exact ((hasDerivAt_pi.mp hv i).congr_of_eventuallyEq (hvel i)).deriv
  change curveAcc c i r + ∑ j, ∑ k, g.christoffel i j k (c r) * curveVel c j r *
    curveVel c k r = 0
  rw [hacc]
  simp_rw [fun j => (hvel j).eq_of_nhds]
  simp only [chartSpray, c, v, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  apply neg_add_eq_zero.mpr
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end PseudoRiemannian.Penrose
