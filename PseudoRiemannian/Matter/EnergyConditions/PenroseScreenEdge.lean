import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenBoundary
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenTransport

/-!
# Reading the surface boundary term in adapted coordinates

The acceleration trace condition in a Fermi chart follows for the
coordinate lines of the surface patch. No initial normal congruence is used.
-/

namespace PseudoRiemannian.Penrose.Surface

open Set Filter
open scoped Topology Matrix

local notation "B" => (Fin 2 → ℝ)

private noncomputable def axis (z : B) (i : Fin 2) (u : ℝ) : B :=
  z + u • Pi.single i (1 : ℝ)

private theorem axis_deriv (z : B) (i : Fin 2) (u : ℝ) :
    HasDerivAt (axis z i) (Pi.single i (1 : ℝ)) u := by
  have h := ((hasDerivAt_id' u).smul_const (Pi.single (M := fun _ : Fin 2 => ℝ) i (1 : ℝ))).const_add z
  rw [one_smul] at h
  exact h

private theorem axis_zero (z : B) (i : Fin 2) : axis z i 0 = z := by simp [axis]

private theorem axis_vel (F : Variation 2 4) (hF : F.Regular 2) {z : B}
    (i : Fin 2) (ρ : Fin 4) {u : ℝ} (h : axis z i u ∈ F.domain) :
    curveVel (F.point ∘ axis z i) ρ u = F.tangent i ρ (axis z i u) := by
  exact ((differentiableAt_pi.mp (F.differentiableAt_point h (by norm_num) hF) ρ)
    |>.hasFDerivAt.comp_hasDerivAt u (axis_deriv z i u)).deriv

private theorem axis_acc (F : Variation 2 4) (hF : F.Regular 2) {z : B} (hz : z ∈ F.domain)
    (i : Fin 2) (ρ : Fin 4) :
    curveAcc (F.point ∘ axis z i) ρ 0 = partialDeriv i (F.tangent i ρ) z := by
  have hz' : axis z i 0 ∈ F.domain := by rwa [axis_zero]
  have he : curveVel (F.point ∘ axis z i) ρ =ᶠ[𝓝 0] F.tangent i ρ ∘ axis z i := by
    filter_upwards [(axis_deriv z i 0).continuousAt (F.isOpen_domain.mem_nhds hz')] with t ht
    exact axis_vel F hF i ρ ht
  have hd := (F.differentiableAt_tangent hz' le_rfl hF i ρ).hasFDerivAt.comp_hasDerivAt 0
    (axis_deriv z i 0)
  have h := (hd.congr_of_eventuallyEq he).deriv
  rw [axis_zero] at h
  rw [show curveAcc (F.point ∘ axis z i) ρ 0 = deriv (curveVel (F.point ∘ axis z i) ρ) 0 by
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]; rfl]
  exact h

private theorem axis_accelerated (F : Variation 2 4) (hF : F.Regular 2) {z : B} (hz : z ∈ F.domain)
    (i : Fin 2) :
    let c := F.point ∘ axis z i
    (fun l => curveAcc c l 0 + ∑ μ, ∑ ν, F.ambient.christoffel l μ ν (c 0) *
      curveVel c μ 0 * curveVel c ν 0) =
      fun l => F.along (fun y ν => F.tangent i ν y) i l z := by
  have hv (ρ : Fin 4) : curveVel (F.point ∘ axis z i) ρ 0 = F.tangent i ρ z := by
    rw [axis_vel F hF i ρ (by rwa [axis_zero]), axis_zero]
  have he : (F.point ∘ axis z i) 0 = F.point z := by rw [Function.comp_apply, axis_zero]
  ext l
  simp only [axis_acc F hF hz, hv, he, Variation.along]

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

private theorem patch_push (s : S) (i : ι) (hi : L.embed s ∈ (A.coord i).source)
    (j : Fin 2) (p : ℝ → Fin 4 → ℝ)
    (he : p =ᶠ[𝓝 0] fun t => A.coord i (L.embed ((L.patch s).symm
      (L.patch s s + t • Pi.single j (1 : ℝ)))))
    (hz : ∀ α μ ν, (A.atlas.chart i).christoffel α μ ν (A.coord i (L.embed s)) = 0) :
    deriv (deriv p) 0 = jacobian (A.atlas.transition (L.index s) i).toFun (L.point s) *ᵥ
      L.patchAcceleration s j := by
  let F := L.parametrization s
  let z := L.patch s s
  let c := F.point ∘ axis z j
  let e := A.atlas.transition (L.index s) i
  have hF : F.Regular 2 := L.parametrization_regular s
  have hmem : z ∈ F.domain := (L.patch s).map_source (L.centre s)
  have hz0 : axis z j 0 ∈ F.domain := by rwa [axis_zero]
  have hj : ContDiffAt ℝ 2 (axis z j) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hc : ContDiffAt ℝ 2 c 0 :=
    ((F.contDiffOn_point hF).contDiffAt (F.isOpen_domain.mem_nhds hz0)).comp _ hj
  have h0 : c 0 = L.point s := by
    simp only [c, Function.comp_apply, axis_zero, F, parametrization, z,
      (L.patch s).left_inv (L.centre s), point]
  have hs := L.inside s (L.centre s)
  have hx : c 0 ∈ e.overlap := by rw [h0]; exact A.overlap (L.index s) i _ hs hi
  have heq : p =ᶠ[𝓝 0] e.toFun ∘ c := by
    have hnear : ContinuousAt (fun u => L.embed ((L.patch s).symm (axis z j u))) 0 :=
      L.embedding.continuous.continuousAt.comp
        (((L.patch s).continuousOn_symm.continuousAt
          ((L.patch s).open_target.mem_nhds hz0)).comp hj.continuousAt)
    have hmi : L.embed ((L.patch s).symm (axis z j 0)) ∈ (A.coord i).source := by
      rwa [axis_zero, show (L.patch s).symm z = s from (L.patch s).left_inv (L.centre s)]
    filter_upwards [he, hj.continuousAt (F.isOpen_domain.mem_nhds hz0),
      hnear ((A.coord i).open_source.mem_nhds hmi)] with t ht hdom hti
    exact ht.trans (A.change _ i _ (L.inside s ((L.patch s).map_target hdom)) hti).symm
  have hgz : ∀ α μ ν, (A.atlas.chart i).christoffel α μ ν (e.toFun (c 0)) = 0 := by
    rw [h0, show e.toFun (L.point s) = _ from A.change _ i _ hs hi]
    exact hz
  have hg : (A.atlas.chart i).IsSmooth 1 :=
    fun μ ν => (A.atlas.smooth_chart i μ ν).of_le (by norm_num)
  have hacc := e.acceleration_in_normal_coordinates hg hc hx heq hgz
  have hcov : (fun l => curveAcc c l 0 + ∑ μ, ∑ ν, F.ambient.christoffel l μ ν (c 0) *
      curveVel c μ 0 * curveVel c ν 0) = L.patchAcceleration s j :=
    axis_accelerated F hF hmem j
  rw [hacc]
  apply congrArg₂ Matrix.mulVec
  · rw [h0]
  · exact hcov

/-- Compute the longitudinal acceleration trace in any chart with
vanishing Christoffels at the centre. The coordinate lines are prescribed
only as germs, so the chosen extensions outside the patch are irrelevant. -/
theorem InitialNormals.trace_eq_of_chart (I : L.InitialNormals) (a : S × Bool)
    (i : ι) (hi : L.embed a.1 ∈ (A.coord i).source)
    (p : Fin 2 → ℝ → Fin 4 → ℝ)
    (he : ∀ j, p j =ᶠ[𝓝 0] fun t => A.coord i (L.embed ((L.patch a.1).symm
      (L.patch a.1 a.1 + t • Pi.single j (1 : ℝ)))))
    (hz : ∀ α μ ν, (A.atlas.chart i).christoffel α μ ν (A.coord i (L.embed a.1)) = 0) :
    (∑ j, (A.atlas.chart i).inner (A.coord i (L.embed a.1)) (deriv (deriv (p j)) 0)
      (jacobian (A.atlas.transition (L.index a.1) i).toFun (L.point a.1) *ᵥ I.data.vel a)) =
        -I.expansion a := by
  rw [← I.boundary_trace a]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := L.inside a.1 (L.centre a.1)
  have hx := A.overlap _ i _ hs hi
  rw [patch_push a.1 i hi j (p j) (he j) hz, ← A.change _ i _ hs hi]
  exact (A.atlas.transition _ i).inner_pushforward hx (L.patchAcceleration a.1 j) (I.data.vel a)

end PseudoRiemannian.Penrose.Surface
