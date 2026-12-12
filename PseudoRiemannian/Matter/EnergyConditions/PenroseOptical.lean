import PseudoRiemannian.Matter.EnergyConditions.PenroseTheorem
import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobiIVP
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorBoundaryAdapted
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorSign

/-! # Optical proof of finite affine lifetime in a null Fermi atlas -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


namespace Surface.InitialNormals

variable (I : L.InitialNormals)
variable [CompactSpace S] [Nonempty S] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]

/-- The same hypotheses and conclusion as `penrose_of_null_fermi_charts`.
Use the full transverse index, rule out an interior zero of the Jacobi
determinant, then apply the optical trace inequality. -/
theorem penrose_optical_of_null_fermi_charts
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (htime : A.Temporal)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : A.HasNullFermiCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  refine I.finite_lifetime_of_bound H ht hc htime hi θ hcont hneg ?_
  intro a γ T h hT hnot
  have hdir := h.nullArc ht hc
  have h0 : γ 0 ∈ range L.embed := ⟨a.1,h.1.symm⟩
  have had := hf γ T hT hdir (SplitAtlas.achronal_of_outside H hdir h0 hnot)
  obtain ⟨F,M,hM,htr,hb⟩ := I.vectorBoundary_of_adapted hL h hT.le had
  have hidx := F.nonnegative_screen_index ht hc hT h hnot hb
  exact time_le_of_screenIndex F.tidal_on hT hM hidx
    (htr.trans (congrFun hθ a).symm) (hneg a) (F.trace_nonneg h hT hn)

end Surface.InitialNormals
end PseudoRiemannian.Penrose
