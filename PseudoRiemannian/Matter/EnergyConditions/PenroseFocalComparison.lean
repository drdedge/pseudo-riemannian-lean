import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobiVariation
import PseudoRiemannian.Matter.EnergyConditions.PenroseFocalMatrix

/-!
# A transverse index criterion for the nonfocal comparison

The geometric hypotheses supply geodesic variations, first-order parallel
screen data and a continuous tidal matrix agreeing with the curvature on
strict prefixes. Here the Jacobi matrix is allowed to be singular. A
negative two-component index test at any strict focal point contradicts
the sign on one-corner profiles, so the nonfocal comparison applies.

Producing the variations with compatible screens and deriving the sign
on one-corner profiles from causal maximality are separate geometric
problems. This criterion does not assume the scalar sign it concludes.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {γ : ℝ → ℝ × X} {J V B : ℝ → M₂} {T θ₀ : ℝ}
  {K : Type*} {N : NullData A K} {a : K}

/-- On every strict prefix, the projected derivatives come from variations
of geodesics. B is computed by the metric, without a determinant condition. -/
def SplitAtlas.CompatibleJacobiPatches (A : SplitAtlas X ι) (γ : ℝ → ℝ × X)
    (T : ℝ) (B J V : ℝ → M₂) : Prop :=
  J 0 = 1 ∧ (V 0)ᵀ = V 0 ∧ TidalOn B T ∧
    ∀ t ∈ Ico 0 T, ∃ P : JacobiPatch A γ J V t, P.tidal = B t

theorem NullData.Segment.jacobiSystem (h : N.Segment a γ T)
    (hp : A.CompatibleJacobiPatches γ T B J V) : JacobiSystem B J V T where
  initial := hp.1
  shape := hp.2.1
  velocity t ht := by
    obtain ⟨P, _⟩ := hp.2.2.2 t ht
    exact P.velocity
  equation t ht := by
    obtain ⟨P, he⟩ := hp.2.2.2 t ht
    rw [← he]
    exact P.acceleration h ht

/-- A strict focal point entails an actual negative one-corner vector test. -/
theorem NullData.Segment.negative_index_of_focal (h : N.Segment a γ T)
    (hp : A.CompatibleJacobiPatches γ T B J V) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (hd : (J s).det = 0) : ∃ W : ScreenTrial s T, W.index (V 0) B < 0 :=
  (h.jacobiSystem hp).negative_index_of_focal hp.2.2.1 hs hd

/-- A vector second-variation criterion. The geometric sign is required
for all continuous transverse tests with one possible corner, including
the perturbations of cut-off Jacobi fields. -/
def SplitAtlas.HasScreenIndexVariation (A : SplitAtlas X ι)
    (γ : ℝ → ℝ × X) (T θ₀ : ℝ) : Prop :=
  ∃ B J V : ℝ → M₂, A.CompatibleJacobiPatches γ T B J V ∧
    V 0 0 0 + V 0 1 1 = θ₀ ∧ NonnegativeScreenIndex (V 0) B T

theorem NullData.Segment.jacobi_of_screenIndex (h : N.Segment a γ T)
    (hV : A.HasScreenIndexVariation γ T θ₀) : A.HasJacobiVariation γ T θ₀ := by
  obtain ⟨B, J, V, hp, htr, hi⟩ := hV
  have hs : V 0 0 1 = V 0 1 0 := congrArg (fun M : M₂ => M 1 0) hp.2.1
  refine ⟨J, V, hp.1, hs, htr, fun t ht => ?_⟩
  obtain ⟨P, _⟩ := hp.2.2.2 t ht
  exact ⟨(h.jacobiSystem hp).det_ne_zero_of_nonnegative hp.2.2.1 hi ht, ⟨P⟩⟩

/-- The traced inequality follows via nonfocality and Riccati comparison.
Neither a time bound nor a regular distribution of optical fields is assumed. -/
theorem NullData.Segment.nonnegativeIndex_of_screenIndex (h : N.Segment a γ T)
    (hT : 0 ≤ T) (hV : A.HasScreenIndexVariation γ T θ₀) : A.NonnegativeIndex γ T θ₀ :=
  h.nonnegativeIndex_of_jacobi hT (h.jacobi_of_screenIndex hV)

end PseudoRiemannian.Penrose
