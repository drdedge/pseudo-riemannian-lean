import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurve
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalChord
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneWedge
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePatch

/-! # Comparing future causal curves with the Milne quotient relation -/

namespace PseudoRiemannian.Penrose.Milne

open Set Real

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)

private theorem lifted_of_chord {p q : Event} {u v : B}
    (h : let P := develop p.1 p.2.1 u
         let Q := develop q.1 q.2.1 v
         Cone (Q 0 - P 0) (Q 1 - P 1) (Q 2 - P 2) (Q 3 - P 3)) :
    Lifted p q (v 0 - u 0) (v 1 - u 1) := by
  change Cone (-tau q * cosh (v 0) - -tau p * cosh (u 0)) (q.2.1 - p.2.1)
    (tau q * sinh (v 0) - tau p * sinh (u 0)) (v 1 - u 1) at h
  have hb := h.boost (-(u 0))
  rw [cosh_neg, sinh_neg] at hb
  unfold Lifted
  rw [cosh_sub, sinh_sub]
  convert hb using 1
  · linear_combination -(tau p) * cosh_sq_sub_sinh_sq (u 0)
  · ring

variable {A : SplitAtlas Space S}
    (hcoord : ∀ i p, A.coord i p = develop p.1 p.2.1 (torusPatch i p.2.2))
    (hsource : ∀ i p, p ∈ (A.coord i).source ↔ p.2.2 ∈ (torusPatch i).source)
    (hmetric : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v w,
      (A.atlas.chart i).inner x v w = ηprod v w)
    (hclock : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v : V,
      (∑ k : Fin 4, (A.coframe i).coframe x 0 k * v k) = v 0)

include hcoord hsource hmetric hclock

/-- On each chart piece, the spatial chord lies in the closed future cone.
Boost to an initial rapidity of zero and then minimize over windings. -/
theorem causal_of_curveReaches {p q : Event} (h : A.CurveReaches p q) : Causal p q := by
  refine A.relation_of_curveReaches Causal.refl (fun h k => h.trans k) ?_ h
  intro i γ a b hab hm hc
  let c := A.coord i ∘ γ
  have hd (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ c t :=
    ((hc t ht).2 i (hm ht)).1.differentiableAt (by norm_num)
  have hcone (t) (ht : t ∈ Icc a b) :
      Cone (deriv c t 0) (deriv c t 1) (deriv c t 2) (deriv c t 3) := by
    have hx : c t ∈ (A.atlas.chart i).domain := by
      rw [← A.target]
      exact (A.coord i).map_source (hm ht)
    obtain ⟨_,hs,hf⟩ := (hc t ht).2 i (hm ht)
    change (A.atlas.chart i).inner (c t) (deriv c t) (deriv c t) ≤ 0 at hs
    change 0 < ∑ k : Fin 4, (A.coframe i).coframe (c t) 0 k * deriv c t k at hf
    rw [hmetric i _ hx, ηprod] at hs
    rw [hclock i _ hx] at hf
    exact ⟨hf.le,by nlinarith only [hs]⟩
  have hch := cone_chord hab.le hd hcone
  simp only [c,Function.comp_apply,hcoord] at hch
  let u := torusPatch i (γ a).2.2
  let v := torusPatch i (γ b).2.2
  have hu : wrap u = (γ a).2.2 := wrap_patch ((hsource i _).mp (hm (left_mem_Icc.mpr hab.le)))
  have hv : wrap v = (γ b).2.2 := wrap_patch ((hsource i _).mp (hm (right_mem_Icc.mpr hab.le)))
  refine (causal_iff_lifted _ _).mpr ⟨v 0-u 0,v 1-u 1,?_,?_,
    lifted_of_chord (u := u) (v := v) hch⟩
  · rw [AddCircle.coe_sub,← hv,← hu]
    rfl
  · rw [AddCircle.coe_sub,← hv,← hu]
    rfl

theorem causal_of_reaches {p q : Event} (h : A.Reaches p q) : Causal p q :=
  causal_of_curveReaches hcoord hsource hmetric hclock (A.curveReaches_of_reaches h)

end PseudoRiemannian.Penrose.Milne
