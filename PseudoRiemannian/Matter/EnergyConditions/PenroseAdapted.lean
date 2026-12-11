import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # From a chart adapted to a ray to the initial screen data -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

open scoped Matrix

/-- The Fermi coordinate hypothesis along one compact geodesic segment.
It involves neither a surface nor variations, scalar bounds or index forms.
The metric is constant along the line, with zero connection coefficients
there. No curvature condition is imposed off the line. -/
def SplitAtlas.Adapted (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (T : ℝ) : Prop :=
  ∃ i, (∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source) ∧
    let x := A.coord i (γ 0)
    let k := deriv (A.coord i ∘ γ) 0
    (∀ t ∈ Icc 0 T, A.coord i (γ t) = x + t • k) ∧
    ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t,
      (A.atlas.chart i).val (x + u • k) = (A.atlas.chart i).val x ∧
      ∀ α μ ν, (A.atlas.chart i).christoffel α μ ν (x + u • k) = 0

/-- A C³ surface germ at each centre suffices. -/
def Surface.RegularThree (L : Surface A S) : Prop :=
  ∀ s, ContDiffAt ℝ 3 (A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm) (L.patch s s)

theorem extend_curve_germ {f : ℝ → V} (hf : ContDiffAt ℝ 3 f 0) :
    ∃ g : ℝ → V, ContDiff ℝ 3 g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn (le_refl 3) (by simp)
  obtain ⟨d,hd,hsd⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump (0 : ℝ) := ⟨d/2, d, half_pos hd, half_lt_self hd⟩
  let r := fun u : ℝ => b u * u
  have hr : ContDiff ℝ 3 r := b.contDiff.mul contDiff_id
  have him (u : ℝ) : r u ∈ s := by
    by_cases h : b u = 0
    · simpa [r,h] using mem_of_mem_nhds hs
    have hu : u ∈ Function.support b := h
    rw [b.support_eq] at hu
    apply hsd
    simpa [r,smul_eq_mul] using convex_ball (0 : ℝ) d (Metric.mem_ball_self hd) hu
      (sub_nonneg.mpr b.le_one) b.nonneg (sub_add_cancel _ _)
  refine ⟨f ∘ r, hfs.comp_contDiff hr him, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) b.rIn_pos] with t ht
  simp [r, b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)]

namespace Surface

/-- Curves on the initial surface in any chosen ambient chart. Their
tangent vectors are the transported orthonormal screen. -/
theorem chart_edges (L : Surface A S) (hL : L.RegularThree) (s : S)
    (i : ι) (hi : L.embed s ∈ (A.coord i).source) :
    ∃ p : Fin 2 → ℝ → V, (∀ j, ContDiff ℝ 3 (p j)) ∧
      (∀ j, p j =ᶠ[𝓝 0] fun t => A.coord i (L.embed ((L.patch s).symm
        (L.patch s s + t • Pi.single j (1 : ℝ))))) ∧
      ∀ j, HasDerivAt (p j) (jacobian (A.atlas.transition (L.index s) i).toFun
        (L.point s) *ᵥ L.tangent s s j) 0 := by
  let U := L.patch s
  let z := U s
  let F := A.coord (L.index s) ∘ L.embed ∘ U.symm
  let τ := A.atlas.transition (L.index s) i
  have hz : z ∈ U.target := U.map_source (L.centre s)
  have h0 : U.symm z = s := U.left_inv (L.centre s)
  have hF : ContDiffAt ℝ 3 F z := hL s
  have he : F z = L.point s := by simp [F,h0,point]
  have hx : L.point s ∈ τ.overlap := A.overlap _ _ _ (L.inside s (L.centre s)) hi
  have hτ : ContDiffAt ℝ 3 τ.toFun (F z) := by
    rw [he]
    exact τ.smooth.contDiffAt (τ.isOpen_overlap.mem_nhds hx)
  let l := fun (j : Fin 2) (t : ℝ) => z + t • (Pi.single j 1 : B)
  have hl (j) : l j 0 = z := by simp [l]
  have hreg (j) : ContDiff ℝ 3 (l j) := by unfold l; fun_prop
  have hD (j) : HasDerivAt (F ∘ l j) (L.tangent s s j) 0 := by
    have hj : HasDerivAt (l j) (Pi.single j 1 : B) 0 := by
      simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j 1 : B)).const_add z)
    have hd : DifferentiableAt ℝ F (l j 0) := by rw [hl]; exact hF.differentiableAt (by simp)
    have h := hd.hasFDerivAt.comp_hasDerivAt 0 hj
    rw [hl] at h
    exact h
  have hf (j) : ContDiffAt ℝ 3 (τ.toFun ∘ F ∘ l j) 0 := by
    have hcomp : ContDiffAt ℝ 3 (τ.toFun ∘ F) (l j 0) := by rw [hl]; exact hτ.comp z hF
    exact hcomp.comp 0 (hreg j).contDiffAt
  choose p hp heq using fun j => extend_curve_germ (hf j)
  refine ⟨p,hp,?_,?_⟩
  · intro j
    have hj : ContinuousAt (L.embed ∘ U.symm ∘ l j) 0 :=
      L.embedding.continuous.continuousAt.comp
        ((U.continuousAt_symm (by rw [hl]; exact hz)).comp (hreg j).continuous.continuousAt)
    have hi' : (L.embed ∘ U.symm ∘ l j) 0 ∈ (A.coord i).source := by simpa [hl,h0] using hi
    filter_upwards [heq j, hj ((A.coord i).open_source.mem_nhds hi'),
      (hreg j).continuous.continuousAt (U.open_target.mem_nhds (by rw [hl]; exact hz))]
      with t ht hti htU
    exact ht.trans (A.change _ _ _ (L.inside s (U.map_target htU)) hti)
  · intro j
    have hdc : DifferentiableAt ℝ (τ.toFun ∘ F ∘ l j) 0 := (hf j).differentiableAt (by simp)
    apply HasDerivAt.congr_of_eventuallyEq _ (heq j)
    have hpt : (F ∘ l j) 0 = L.point s := by simp [hl,he]
    have hv := τ.chartVelocity (hD j).differentiableAt (hpt.symm ▸ hx)
      (Filter.EventuallyEq.rfl : (τ.toFun ∘ F ∘ l j) =ᶠ[𝓝 0] _)
    apply hasDerivAt_pi.mpr
    intro a
    have hda := hasDerivAt_pi.mp hdc.hasDerivAt a
    have hv' := hv a
    rw [hpt] at hv'
    have hvel (μ) : curveVel (F ∘ l j) μ 0 = L.tangent s s j μ :=
      (hasDerivAt_pi.mp (hD j) μ).deriv
    simp_rw [hvel] at hv'
    have hEq : deriv (τ.toFun ∘ F ∘ l j) 0 a =
        (jacobian τ.toFun (L.point s) *ᵥ L.tangent s s j) a := hda.deriv.symm.trans hv'
    exact hEq ▸ hda

end Surface
end PseudoRiemannian.Penrose
