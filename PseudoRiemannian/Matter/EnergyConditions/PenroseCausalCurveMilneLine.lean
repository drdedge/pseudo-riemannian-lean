import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalOrder
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCoord
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Projecting a covering-space line through changing local lifts -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter Real
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))


private theorem translate_line (c : B) (x v : V) (t : ℝ) :
    deck c (x + t • v) = deck c x + t • boostLinear (c 0) v := by
  rw [deck, deck, map_add, map_smul]
  abel

theorem translate_future (c : B) {v : V} (hv : 0 < v 0) (hn : ηprod v v ≤ 0) :
    0 < boostLinear (c 0) v 0 := by
  change 0 < cosh (c 0) * v 0 - sinh (c 0) * v 2
  apply sub_pos.mpr
  have h : (v 2)^2 ≤ (v 0)^2 := by
    unfold ηprod at hn
    nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
  by_contra! hle
  have hsq := pow_le_pow_left₀ (mul_pos (cosh_pos (c 0)) hv).le hle 2
  rw [mul_pow,mul_pow,cosh_sq] at hsq
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (sinh (c 0)))]

def projectLift (o : B) (v : V) : Event :=
  ((recover v).1,(recover v).2.1,wrap ((recover v).2.2 + o))

theorem project_develop (o : B) (t x : ℝ) (u : B) :
    projectLift o (develop t x u) = (t,x,wrap (u + o)) := by
  simp [projectLift,recover_develop]

theorem project_continuous (o : B) {v : V} (hv : v ∈ wedge) :
    ContinuousAt (projectLift o) v := by
  have h := continuous_recover.continuousAt (inertial.open_target.mem_nhds hv)
  have hw : Continuous wrap := by
    unfold wrap
    exact (AddCircle.continuous_mk' 1 |>.comp (continuous_apply 0)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_apply 1))
  exact h.fst.prodMk (h.snd.fst.prodMk
    (hw.continuousAt.comp (h.snd.snd.add continuousAt_const)))

variable (A : SplitAtlas Space S)
  (hcoord : ∀ i p, A.coord i p = develop p.1 p.2.1 (torusPatch i p.2.2))
  (hsource : ∀ i p, p ∈ (A.coord i).source ↔ p.2.2 ∈ (torusPatch i).source)

include hcoord hsource in
theorem line_in_chart (o : B) (x v : V) (t : ℝ) (ht : x + t • v ∈ wedge)
    (i : S) (hi : projectLift o (x + t • v) ∈ (A.coord i).source) :
    ∃ c : B, (A.coord i ∘ fun s : ℝ => projectLift o (x + s • v)) =ᶠ[𝓝 t]
      (fun s : ℝ => deck c x + s • boostLinear (c 0) v) := by
  let f := fun s : ℝ => x + s • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hm : ∀ᶠ s in 𝓝 t, f s ∈ wedge :=
    hf.continuousAt.eventually (inertial.open_target.mem_nhds ht)
  have hr : ContinuousAt (recover ∘ f) t :=
    (continuous_recover.continuousAt (inertial.open_target.mem_nhds ht)).comp (f := f) hf.continuousAt
  let u := fun s => (recover (f s)).2.2 + o
  have hu : ContinuousAt u t := hr.snd.snd.add continuousAt_const
  have hs : wrap (u t) ∈ (torusPatch i).source := (hsource i _).mp hi
  let c := torusPatch i (wrap (u t)) - u t
  have he : ∀ᶠ s in 𝓝 t, torusPatch i (wrap (u s)) = u s + c :=
    hu.eventually (patch_translation hs (show wrap (u t) = _ from rfl))
  refine ⟨o+c,?_⟩
  filter_upwards [hm,he] with s hs' he'
  rw [Function.comp_apply, hcoord]
  change develop (recover (f s)).1 (recover (f s)).2.1 (torusPatch i (wrap (u s))) = _
  rw [he', show u s + c = (recover (f s)).2.2 + (o+c) from add_assoc _ _ _,
    deck_develop, develop_recover hs']
  exact translate_line _ x v s

end
end PseudoRiemannian.Penrose.Milne
