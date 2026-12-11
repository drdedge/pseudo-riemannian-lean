import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The chart geodesic spray and its continuous flow

On any C² chart the geodesic spray is C¹. If one chart covers the family
of ray segments under consideration, its spray supplies a concrete
`SprayLift` and hence joint continuity of the endpoint map. This is a
sufficient condition, not a construction of a global chart in general.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

/-- The geodesic equation as an autonomous first-order equation on
position and velocity. -/
noncomputable def chartSpray (g : MetricField 4) (p : V × V) : V × V :=
  (p.2, fun i => -(∑ j, ∑ k, g.christoffel i j k p.1 * p.2 j * p.2 k))

/-- On an open chart, a C² metric supplies a C¹ spray. -/
theorem chartSpray_smooth {g : MetricField 4} (hg : g.IsSmooth 2) {p : V × V}
    (hp : p.1 ∈ g.domain) : ContDiffAt ℝ 1 (chartSpray g) p := by
  have hvel (i : Fin 4) : ContDiffAt ℝ 1 (fun x : V × V => x.2 i) p :=
    contDiffAt_pi.mp contDiffAt_snd i
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr (fun i => ?_))
  refine ContDiffAt.neg (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_)
  have hΓ := (g.contDiffOn_christoffel (k := 1) hg i j k).contDiffAt
    (g.isOpen_domain.mem_nhds hp)
  exact ((hΓ.comp p contDiffAt_fst).mul (hvel j)).mul (hvel k)

/-- Phase lift of a parametrized coordinate curve. -/
noncomputable def phaseCurve (c : ℝ → V) (t : ℝ) : V × V :=
  (c t, fun i => curveVel c i t)

/-- A chart geodesic satisfies the first-order equation for the spray. -/
theorem phaseCurve_hasDerivAt {g : MetricField 4} {c : ℝ → V} {t : ℝ}
    (hc : ContDiffAt ℝ 2 c t) (hgeo : g.IsGeodesicAt c t) :
    HasDerivAt (phaseCurve c) (chartSpray g (phaseCurve c t)) t := by
  have hv : HasDerivAt c (fun i => curveVel c i t) t :=
    hasDerivAt_pi.mpr fun i =>
      ((contDiffAt_pi.mp hc i).differentiableAt (by norm_num)).hasDerivAt
  refine hv.prodMk (hasDerivAt_pi.mpr fun i => ?_)
  change HasDerivAt (curveVel c i)
    (-(∑ j, ∑ k, g.christoffel i j k (c t) * curveVel c j t * curveVel c k t)) t
  rw [← eq_neg_of_add_eq_zero_left (hgeo i)]
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun s => c s i)) t :=
    (contDiffAt_pi.mp hc i).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h1 : ContDiffAt ℝ 1 (deriv (fun s => c s i)) t :=
    hfd.clm_apply contDiffAt_const
  have he : curveAcc c i t = deriv (deriv (fun s => c s i)) t := by
    simp [curveAcc, iteratedDeriv_succ]
  rw [he]
  exact (h1.differentiableAt one_ne_zero).hasDerivAt

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} [TopologicalSpace K]

/-- If all the relevant segments stay in the same chart and the initial
position and chart velocity depend continuously on their label, use the
coordinate geodesic spray to represent all those initial-value problems. -/
noncomputable def chartSprayLift (N : NullData A K) (i : ι)
    (hi : ∀ a, N.index a = i) (hs : Continuous N.start) (hv : Continuous N.vel)
    (hstay : ∀ a γ t, 0 ≤ t → N.Segment a γ t →
      ∀ r ∈ Icc 0 t, γ r ∈ (A.coord i).source) :
    SprayLift N (V × V) where
  domain := (A.atlas.chart i).domain ×ˢ univ
  isOpen_domain := (A.atlas.chart i).isOpen_domain.prod isOpen_univ
  spray := chartSpray (A.atlas.chart i)
  smooth := fun _ hp => chartSpray_smooth (A.atlas.smooth_chart i) hp.1
  start a := (A.coord i (N.start a), N.vel a)
  continuous_start := by
    refine ((A.coord i).continuousOn.comp_continuous hs ?_).prodMk hv
    intro a
    rw [← hi a]
    exact N.source a
  base p := (A.coord i).symm p.1
  continuous_base := by
    refine (A.coord i).continuousOn_symm.comp continuous_fst.continuousOn ?_
    intro p hp
    rw [A.target]
    exact hp.1
  lift := by
    intro a γ t ht hseg
    let c := A.coord i ∘ γ
    have hmem := hstay a γ t ht hseg
    refine ⟨phaseCurve c, ?_, ?_, ?_⟩
    · have hd := hseg.2.1
      rw [hi a] at hd
      refine Prod.ext ?_ ?_
      · change A.coord i (γ 0) = A.coord i (N.start a)
        rw [hseg.1]
      · funext j
        exact (hasDerivAt_pi.mp hd j).deriv
    · intro r hr
      have h := (hseg.2.2 r hr).2 i (hmem r hr)
      refine ⟨⟨?_, mem_univ _⟩, phaseCurve_hasDerivAt h.1 h.2.1⟩
      rw [← A.target]
      exact (A.coord i).map_source (hmem r hr)
    · exact (A.coord i).left_inv (hmem t (right_mem_Icc.mpr ht))

/-- A concrete sufficient condition for the two flow inputs of
`null_geodesic_incompleteness`, using actual C² metric coefficients. -/
theorem exists_continuous_chart_flow (N : NullData A K) (i : ι)
    (hi : ∀ a, N.index a = i) (hs : Continuous N.start) (hv : Continuous N.vel)
    (hstay : ∀ a γ t, 0 ≤ t → N.Segment a γ t →
      ∀ r ∈ Icc 0 t, γ r ∈ (A.coord i).source) :
    ∃ F : K × ℝ → ℝ × X, ContinuousOn F N.flowDomain ∧
      ∀ a γ t, 0 ≤ t → N.Segment a γ t → F (a, t) = γ t :=
  (chartSprayLift N i hi hs hv hstay).exists_continuous_flow

end PseudoRiemannian.Penrose
