import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrap
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausal
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Covering.AddCircle

/-! # Local real lifts of the two periodic coordinates -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)


def pairCoords : (ℝ × ℝ) ≃ₜ B where
  toFun a := ![a.1,a.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

private theorem lift_exists (s : C) :
    ∃ e : OpenPartialHomeomorph C ℝ, s ∈ e.source ∧ ∀ y, e.symm y = (y : C) := by
  induction s using QuotientAddGroup.induction_on with
  | _ x =>
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (x - 1/2)
    have hx : x ∈ e.source := by
      change x - 1/2 < x ∧ x < x - 1/2 + 1
      constructor <;> linarith
    exact ⟨e.symm, e.map_source hx, fun _ => rfl⟩

def localLift (s : C) := (lift_exists s).choose

theorem localLift_centre (s : C) : s ∈ (localLift s).source :=
  (lift_exists s).choose_spec.1

theorem localLift_symm (s : C) (y : ℝ) : (localLift s).symm y = (y : C) :=
  (lift_exists s).choose_spec.2 y

def torusPatch (s : S) : OpenPartialHomeomorph S B :=
  ((localLift s.1).prod (localLift s.2)).trans pairCoords.toOpenPartialHomeomorph

theorem torusPatch_centre (s : S) : s ∈ (torusPatch s).source :=
  ⟨⟨localLift_centre s.1, localLift_centre s.2⟩, trivial⟩

def wrap (y : B) : S := (↑(y 0), ↑(y 1))

theorem torusPatch_symm (s : S) (y : B) : (torusPatch s).symm y = wrap y :=
  Prod.ext (localLift_symm s.1 (y 0)) (localLift_symm s.2 (y 1))

theorem wrap_patch {s y : S} (hy : y ∈ (torusPatch s).source) :
    wrap (torusPatch s y) = y := by
  rw [← torusPatch_symm s, (torusPatch s).left_inv hy]

/-- Near an overlap point, a change of lift adds a constant vector. -/
theorem patch_translation {s y : S} {u : B} (hs : y ∈ (torusPatch s).source)
    (hu : wrap u = y) :
    ∀ᶠ v in 𝓝 u, torusPatch s (wrap v) = v + (torusPatch s y - u) := by
  have hm : ∀ᶠ v in 𝓝 u, v + (torusPatch s y - u) ∈ (torusPatch s).target := by
    have hc : ContinuousAt (fun v : B => v + (torusPatch s y - u)) u :=
      continuousAt_id.add continuousAt_const
    apply hc.eventually
    apply (torusPatch s).open_target.mem_nhds
    dsimp only
    rw [show u + (torusPatch s y - u) = torusPatch s y by abel]
    exact (torusPatch s).map_source hs
  filter_upwards [hm] with v hv
  have ha (a b : B) : wrap (a+b) = wrap a + wrap b := by
    ext <;> simp [wrap]
  have hb (a b : B) : wrap (a-b) = wrap a - wrap b := by
    ext <;> simp [wrap]
  have he := (torusPatch s).right_inv hv
  rw [torusPatch_symm, ha, hb, wrap_patch hs, hu, sub_self, add_zero] at he
  exact he

end
end PseudoRiemannian.Penrose.Milne
