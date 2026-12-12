import PseudoRiemannian.Matter.EnergyConditions.ClassicalGaussLemma
import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalNeighbourhood
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Normal patches from endpoint-dependent affine geodesics

The derivative of the terminal velocity with respect to the endpoint
is the identity on the diagonal. Indeed the terminal velocity differs
from the displacement by the integral of time times acceleration. This
correction has zero first derivative at a constant geodesic since the
coordinate acceleration is quadratic in the velocity.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval Matrix

local notation "V" => (Fin 4 → ℝ)

/-- A local two-point family. Geodesics must stay in the metric chart,
and need not stay in the smaller open set of endpoints. -/
structure NormalVariation (g : MetricField 4) (D : Set V) where
  isOpen : IsOpen D
  c : V → V → ℝ → V
  regular : ∀ x ∈ D, ∀ y ∈ D, ∀ r ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ 2 (fun p : (V × V) × ℝ => c p.1.1 p.1.2 p.2) ((x,y),r)
  start : ∀ x ∈ D, ∀ y ∈ D, c x y 0 = x
  stop : ∀ x ∈ D, ∀ y ∈ D, c x y 1 = y
  diagonal : ∀ x ∈ D, ∀ r ∈ Icc (0:ℝ) 1, c x x r = x
  geodesic : ∀ x ∈ D, ∀ y ∈ D, g.IsGeodesic (c x y) (Icc 0 1)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Each event has a chart in which nearby endpoints can be joined by
affine geodesics depending C² on both endpoints and parameter. -/
def HasNormalVariations : Prop :=
  ∀ p : M, ∃ i, p ∈ (A.coord i).source ∧ ∃ D : Set V,
    A.coord i p ∈ D ∧ Nonempty (NormalVariation (A.atlas.chart i) D)

namespace NormalVariation

variable {g : MetricField 4} {D : Set V} (F : NormalVariation g D)
  {x y : V} {r : ℝ}

theorem regular_left (hx : x ∈ D) (hy : y ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (Function.uncurry (F.c x)) (y,r) :=
  (F.regular x hx y hy r hr).comp (y,r)
    (f := fun z : V × ℝ => ((x,z.1),z.2)) (by fun_prop)

theorem regular_time (hx : x ∈ D) (hy : y ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (F.c x y) r :=
  (F.regular_left hx hy hr).comp r (f := fun t => (y,t)) (by fun_prop)

theorem velocity_regular (hx : x ∈ D) (hy : y ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (fun z : (V × V) × ℝ => deriv (F.c z.1.1 z.1.2) z.2) ((x,y),r) := by
  let f := fun z : (V × V) × ℝ => F.c z.1.1 z.1.2 z.2
  have hd : ContDiffAt ℝ 2 f ((x,y),r) := F.regular x hx y hy r hr
  have h := (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    (contDiffAt_const (c := ((0,1) : (V × V) × ℝ)))
  apply h.congr_of_eventuallyEq
  filter_upwards [hd.eventually (by simp)] with z hz
  exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

theorem diagonal_velocity (hx : x ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    deriv (F.c x x) r = 0 := by
  have hv := ((F.regular_time hx hx hr).differentiableAt (by norm_num)).hasDerivAt
  have ht : HasDerivWithinAt (F.c x x) 0 (Icc (0:ℝ) 1) r :=
    (hasDerivAt_const r x).hasDerivWithinAt.congr (fun t ht => F.diagonal x hx t ht)
      (F.diagonal x hx r hr)
  have hu := uniqueDiffOn_Icc zero_lt_one r hr
  exact (hv.hasDerivWithinAt.derivWithin hu).symm.trans (ht.derivWithin hu)

noncomputable def correction (x y : V) (r : ℝ) : V := fun i =>
  r * ∑ j, (-(∑ k, g.christoffel i k j (F.c x y r) * deriv (F.c x y) r k)) *
    deriv (F.c x y) r j

private theorem velocity_component_regular (hx : x ∈ D) (hy : y ∈ D)
    (hr : r ∈ Icc (0:ℝ) 1) (j : Fin 4) :
    ContDiffAt ℝ 1 (fun z : V × ℝ => deriv (F.c x z.1) z.2 j) (y,r) := by
  have hv := (F.velocity_regular hx hy hr).comp (y,r)
    (f := fun z : V × ℝ => ((x,z.1),z.2)) (by fun_prop)
  exact contDiffAt_pi.mp hv j

variable (hg : g.IsSmooth 2)

include hg

private theorem christoffel_regular (hx : x ∈ D) (hy : y ∈ D)
    (hr : r ∈ Icc (0:ℝ) 1) (i k j : Fin 4) :
    ContDiffAt ℝ 1 (fun z : V × ℝ => g.christoffel i k j (F.c x z.1 z.2)) (y,r) := by
  have hc : ContDiffAt ℝ 1 (fun z : V × ℝ => F.c x z.1 z.2) (y,r) :=
    (F.regular_left hx hy hr).of_le (by norm_num)
  have hΓ := (g.contDiffOn_christoffel (k := 1) hg i k j).contDiffAt
    (g.isOpen_domain.mem_nhds (F.geodesic x hx y hy r hr).1)
  exact hΓ.comp (y,r) (f := fun z : V × ℝ => F.c x z.1 z.2) hc

private theorem coefficient_regular (hx : x ∈ D) (hy : y ∈ D)
    (hr : r ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    ContDiffAt ℝ 1 (fun z : V × ℝ =>
      -(∑ k, g.christoffel i k j (F.c x z.1 z.2) * deriv (F.c x z.1) z.2 k)) (y,r) := by
  have hsum : ContDiffAt ℝ 1 (fun z : V × ℝ =>
      ∑ k, g.christoffel i k j (F.c x z.1 z.2) * deriv (F.c x z.1) z.2 k) (y,r) := by
    refine ContDiffAt.sum fun k _ => ?_
    exact (F.christoffel_regular hg hx hy hr i k j).mul
      (F.velocity_component_regular hx hy hr k)
  exact hsum.neg

theorem correction_regular (hx : x ∈ D) (hy : y ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (Function.uncurry (F.correction x)) (y,r) := by
  unfold Function.uncurry correction
  refine contDiffAt_pi.mpr fun i => contDiffAt_snd.mul (ContDiffAt.sum fun j _ => ?_)
  exact (F.coefficient_regular hg hx hy hr i j).mul (F.velocity_component_regular hx hy hr j)

theorem correction_integral (hx : x ∈ D) (hy : y ∈ D) :
    deriv (F.c x y) 1 = y - x + ∫ t in (0:ℝ)..1, F.correction x y t := by
  let c := F.c x y
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => u • deriv c u - c u) (F.correction x y t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hc : ContDiffAt ℝ 2 c t := F.regular_time hx hy ht
    have hv := (hc.differentiableAt (by norm_num)).hasDerivAt
    have ha := velocity_parallel hc (F.geodesic x hx y hy t ht).2
    have hvel (i : Fin 4) : curveVel c i t = deriv c t i := (hasDerivAt_pi.mp hv i).deriv
    apply (((hasDerivAt_id' t).smul ha).sub hv).congr_deriv
    rw [one_smul,add_sub_cancel_right]
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,parallelCoeff,hvel]
    rfl
  have hcont : ContinuousOn (F.correction x y) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((F.correction_regular hg hx hy ht).continuousAt.comp
      (f := fun u : ℝ => (y,u)) (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  dsimp [c]
  rw [one_smul,zero_smul,F.start x hx y hy,F.stop x hx y hy]
  abel

theorem correction_derivative (hx : x ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (fun y => F.correction x y r) x = 0 := by
  let v := fun y => deriv (F.c x y) r
  have hv : DifferentiableAt ℝ v x :=
    ((F.velocity_regular hx hx hr).differentiableAt one_ne_zero).comp x
      (f := fun y => ((x,y),r)) (by fun_prop)
  have hz : v x = 0 := F.diagonal_velocity hx hr
  let B := fun i j y => -(∑ k, g.christoffel i k j (F.c x y r) * v y k)
  have hB (i j : Fin 4) : DifferentiableAt ℝ (B i j) x :=
    ((F.coefficient_regular hg hx hx hr i j).differentiableAt one_ne_zero).comp x
      (f := fun y => (y,r)) (by fun_prop)
  have hterm (i j : Fin 4) : HasFDerivAt (fun y => B i j y * v y j) (0 : V →L[ℝ] ℝ) x := by
    have hbz : B i j x = 0 := by simp [B,hz]
    have h := (hB i j).hasFDerivAt.fun_mul (differentiableAt_pi.mp hv j).hasFDerivAt
    simpa only [hbz,hz,Pi.zero_apply,zero_smul,add_zero] using h
  have hi (i : Fin 4) : HasFDerivAt (fun y => F.correction x y r i) (0 : V →L[ℝ] ℝ) x := by
    have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm i j)).const_mul r
    simp only [Finset.sum_const_zero,smul_zero] at h
    exact h
  have hh := (hasFDerivAt_pi.mpr hi).fderiv
  rw [hh]
  ext
  rfl

/-- At coinciding endpoints the first-order terminal velocity is the
coordinate displacement. -/
theorem linearization (hx : x ∈ D) :
    HasFDerivAt (fun y => deriv (F.c x y) 1) (ContinuousLinearMap.id ℝ V) x := by
  have hdiff : ContDiffOn ℝ 1 (Function.uncurry (F.correction x))
      (D ×ˢ uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ hz => (F.correction_regular hg hx hz.1 hz.2).contDiffWithinAt
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (F.isOpen.mem_nhds hx) hdiff
  have hzero : (∫ t in (0:ℝ)..1, fderiv ℝ (fun y => F.correction x y t) x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le zero_le_one]
      exact fun _ ht => F.correction_derivative hg hx ht)]
    simp
  rw [hzero] at hd
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).add hd
  rw [add_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [F.isOpen.mem_nhds hx] with y hy using F.correction_integral hg hx hy

/-- All the radial and first-variation properties used in the local
causality argument follow from the two-point family. -/
noncomputable def toNormalPatch (F : NormalVariation g D) (hg : g.IsSmooth 2) : NormalPatch g D where
  isOpen := F.isOpen
  domain := by
    intro x hx
    have h := (F.geodesic x hx x hx 0 (left_mem_Icc.mpr zero_le_one)).1
    rwa [F.start x hx x hx] at h
  R x y := deriv (F.c x y) 1
  continuous := by
    intro z hz
    have hv := F.velocity_regular hz.1 hz.2 (right_mem_Icc.mpr zero_le_one)
    exact (hv.continuousAt.comp (f := fun p => (p,(1:ℝ))) (by fun_prop)).continuousWithinAt
  diagonal _ hx := F.diagonal_velocity hx (right_mem_Icc.mpr zero_le_one)
  linearization _ hx := F.linearization hg hx
  radial x hx y hy hxy := by
    have hc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (F.c x y) t :=
      fun _ h => F.regular_time hx hy h
    have hgeo := F.geodesic x hx y hy
    have hne : F.c x y 0 ≠ F.c x y 1 := by
      rw [F.start _ hx _ hy,F.stop _ hx _ hy]
      exact hxy
    exact ⟨F.c x y,F.start _ hx _ hy,F.stop _ hx _ hy,rfl,hgeo,
      fun t ht => ⟨hc t ht,geodesic_velocity_ne_zero hg hc hgeo hne t ht⟩⟩
  gauss x hx _ _ ht hη :=
    gaussLemma hg F.isOpen (F.c x) (fun _ hy _ hr => F.regular_left hx hy hr)
      (F.geodesic x hx) (F.start x hx) (F.stop x hx) ht hη

end NormalVariation

theorem HasNormalVariations.hasNormalNeighbourhoods (h : A.HasNormalVariations) :
    A.HasNormalNeighbourhoods := by
  intro p
  obtain ⟨i,hi,D,hD,⟨F⟩⟩ := h p
  exact ⟨i,hi,D,hD,⟨F.toNormalPatch (A.atlas.smooth_chart i)⟩⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
