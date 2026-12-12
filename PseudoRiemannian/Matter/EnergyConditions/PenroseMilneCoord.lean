import PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePatch
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneWedge

/-! # The Milne quotient atlas and its local boost transitions -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)

open Real

def coord (s : S) : OpenPartialHomeomorph Event V :=
  ((OpenPartialHomeomorph.refl ℝ).prod
    ((OpenPartialHomeomorph.refl ℝ).prod (torusPatch s))).trans inertial

theorem coord_source (s : S) (p : Event) :
    p ∈ (coord s).source ↔ p.2.2 ∈ (torusPatch s).source :=
  ⟨fun h => h.1.2.2, fun h => ⟨⟨trivial,trivial,h⟩,trivial⟩⟩

theorem coord_apply (s : S) (p : Event) :
    coord s p = develop p.1 p.2.1 (torusPatch s p.2.2) := rfl

theorem coord_embed (s y : S) : coord s (embed y) = torusLift (torusPatch s y) := by
  simp [coord_apply, embed, develop, torusLift]

theorem coord_inverse (s : S) (v : V) :
    (coord s).symm v = ((recover v).1, (recover v).2.1, wrap (recover v).2.2) := by
  exact Prod.ext rfl (Prod.ext rfl (torusPatch_symm s _))

def boostLinear (a : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v : V => ![cosh a * v 0 - sinh a * v 2, v 1,
      cosh a * v 2 - sinh a * v 0, v 3]
    map_add' := by
      intro v w
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c v
      ext i
      fin_cases i <;> simp <;> ring } : V →ₗ[ℝ] V)

theorem boost_inner (a : ℝ) (v w : V) :
    ηprod (boostLinear a v) (boostLinear a w) = ηprod v w := by
  change -((cosh a * v 0 - sinh a * v 2) * (cosh a * w 0 - sinh a * w 2)) +
    v 1 * w 1 + (cosh a * v 2 - sinh a * v 0) * (cosh a * w 2 - sinh a * w 0) +
    v 3 * w 3 = _
  unfold ηprod
  linear_combination (v 2 * w 2 - v 0 * w 0) * Real.cosh_sq_sub_sinh_sq a

def deck (b : B) (v : V) : V := boostLinear (b 0) v + ![0,0,0,b 1]

theorem deck_develop (b : B) (t x : ℝ) (u : B) :
    develop t x (u+b) = deck b (develop t x u) := by
  ext i
  fin_cases i
  · change -exp (-t) * cosh (u 0 + b 0) =
      cosh (b 0) * (-exp (-t) * cosh (u 0)) - sinh (b 0) * (exp (-t) * sinh (u 0)) + 0
    rw [cosh_add]
    ring
  · exact (add_zero x).symm
  · change exp (-t) * sinh (u 0 + b 0) =
      cosh (b 0) * (exp (-t) * sinh (u 0)) - sinh (b 0) * (-exp (-t) * cosh (u 0)) + 0
    rw [sinh_add]
    ring
  · rfl

theorem local_deck (s j : S) (v : V) (hv : v ∈ (coord s).target)
    (hj : (coord s).symm v ∈ (coord j).source) :
    ∃ b, (coord j ∘ (coord s).symm) =ᶠ[𝓝 v] deck b := by
  have hw : v ∈ wedge := hv.1
  have hr := (continuous_recover.continuousAt (inertial.open_target.mem_nhds hw)).snd.snd
  rw [coord_inverse, coord_source] at hj
  have ht := hr.eventually (patch_translation hj (u := (recover v).2.2) rfl)
  refine ⟨torusPatch j (wrap (recover v).2.2) - (recover v).2.2, ?_⟩
  filter_upwards [ht, inertial.open_target.mem_nhds hw] with w he hm
  rw [Function.comp_apply, coord_inverse, coord_apply]
  dsimp only
  rw [he, deck_develop, develop_recover hm]


end
end PseudoRiemannian.Penrose.Milne
