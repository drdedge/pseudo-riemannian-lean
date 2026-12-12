import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneWedge
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePatch
import PseudoRiemannian.Matter.EnergyConditions.PenroseFuture
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Strict positivity of the Milne time derivative on timelike curves -/

namespace PseudoRiemannian.Penrose.Milne

open Set Real

local notation "V" => (Fin 4 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)

/-- Both null coordinates of a timelike curve strictly decrease in the
contracting wedge. The time coordinate is minus their mean logarithm. -/
theorem recover_time_deriv_pos {c : ℝ → V} {t : ℝ} (hx : c t ∈ wedge)
    (hd : DifferentiableAt ℝ c t) (hv : ηprod (deriv c t) (deriv c t) < 0)
    (hf : 0 < deriv c t 0) : 0 < deriv (fun s => (recover (c s)).1) t := by
  have hs : (deriv c t 2)^2 < (deriv c t 0)^2 := by
    unfold ηprod at hv
    nlinarith only [hv, sq_nonneg (deriv c t 1), sq_nonneg (deriv c t 3)]
  have hb : |deriv c t 2| < deriv c t 0 := by
    simpa only [abs_of_pos hf] using (sq_lt_sq.mp hs)
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  have he := hasDerivAt_pi.mp hd.hasDerivAt
  have hp : HasDerivAt (fun s => plus (c s)) (plus (deriv c t)) t :=
    (he 0).neg.add (he 2)
  have hm : HasDerivAt (fun s => minus (c s)) (minus (deriv c t)) t :=
    (he 0).neg.sub (he 2)
  have dp : plus (deriv c t) < 0 := by unfold plus; linarith
  have dm : minus (deriv c t) < 0 := by unfold minus; linarith
  have hd' : HasDerivAt (fun s => (recover (c s)).1)
      (-(plus (deriv c t) / plus (c t) + minus (deriv c t) / minus (c t))/2) t :=
    ((hp.log (ne_of_gt hx.1)).add (hm.log (ne_of_gt hx.2))).neg.div_const 2
  rw [hd'.deriv]
  exact div_pos (neg_pos.mpr (add_neg (div_neg_of_neg_of_pos dp hx.1)
    (div_neg_of_neg_of_pos dm hx.2))) (by norm_num)

/-- The quotient's global time is temporal for the local inertial atlas. -/
theorem milne_temporal {A : SplitAtlas Space S}
    (hcoord : ∀ i p, A.coord i p = develop p.1 p.2.1 (torusPatch i p.2.2))
    (hmetric : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v w,
      (A.atlas.chart i).inner x v w = ηprod v w)
    (hclock : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v : V,
      (∑ k : Fin 4, (A.coframe i).coframe x 0 k * v k) = v 0) : A.Temporal := by
  intro γ t h
  obtain ⟨i, hi⟩ := A.cover (γ t)
  let c := A.coord i ∘ γ
  have hx : c t ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source hi
  have hm : c t ∈ wedge := by
    rw [show c t = _ from hcoord i (γ t)]
    exact develop_mem _ _ _
  obtain ⟨hd,hv,hf⟩ := h.2 i hi
  change (A.atlas.chart i).inner (c t) (deriv c t) (deriv c t) < 0 at hv
  change 0 < ∑ k : Fin 4, (A.coframe i).coframe (c t) 0 k * deriv c t k at hf
  rw [hmetric i _ hx] at hv
  rw [hclock i _ hx] at hf
  have ht : (fun s => (γ s).1) = (fun s => (recover (c s)).1) := by
    funext s
    simp only [c,Function.comp_apply,hcoord,recover_develop]
  rw [ht]
  exact recover_time_deriv_pos hm (hd.differentiableAt (by norm_num)) hv hf

end PseudoRiemannian.Penrose.Milne
