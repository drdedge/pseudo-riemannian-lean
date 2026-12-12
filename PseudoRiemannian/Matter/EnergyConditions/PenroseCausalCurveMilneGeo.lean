import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveMilneLine
import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurve

/-! # Every nonconstant future causal covering chord projects to a causal leg -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter Real
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))


private theorem affine_jet (x v : V) (t : ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => x + s • v) t ∧
    deriv (fun s : ℝ => x + s • v) t = v ∧
    ∀ j, curveAcc (fun s : ℝ => x + s • v) j t = 0 := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at h
  refine ⟨(contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt,h.deriv,?_⟩
  intro j
  have hd : deriv (fun s : ℝ => (x + s • v) j) = fun _ => v j := by
    ext u
    have hu := ((hasDerivAt_id' u).mul_const (v j)).const_add (x j)
    rw [one_mul] at hu
    exact hu.deriv
  rw [curveAcc, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,hd]
  exact deriv_const _ _

variable (A : SplitAtlas Space S)
  (hcoord : ∀ i p, A.coord i p = develop p.1 p.2.1 (torusPatch i p.2.2))
  (hsource : ∀ i p, p ∈ (A.coord i).source ↔ p.2.2 ∈ (torusPatch i).source)
  (hmetric : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v w,
    (A.atlas.chart i).inner x v w = ηprod v w)
  (hclock : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v : V,
    (∑ k : Fin 4, (A.coframe i).coframe x 0 k * v k) = v 0)
  (hgamma : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ j k l,
    (A.atlas.chart i).christoffel j k l x = 0)

include hcoord hsource hmetric hclock hgamma in
private theorem projected_jet (o : B) (x v : V) (hv : 0 < v 0)
    (hn : ηprod v v ≤ 0) (t : ℝ) (ht : x + t • v ∈ wedge)
    (i : S) (hi : projectLift o (x + t • v) ∈ (A.coord i).source) :
    let f := A.coord i ∘ fun s : ℝ => projectLift o (x + s • v)
    ContDiffAt ℝ 2 f t ∧ (A.atlas.chart i).IsGeodesicAt f t ∧
      (A.atlas.chart i).inner (f t) (deriv f t) (deriv f t) = ηprod v v ∧
      (A.coframe i).IsFutureDirected (f t) (deriv f t) := by
  intro f
  have hx : f t ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source hi
  obtain ⟨c,hc⟩ := line_in_chart A hcoord hsource o x v t ht i hi
  obtain ⟨hs,hd,ha⟩ := affine_jet (deck c x) (boostLinear (c 0) v) t
  have hd' : deriv f t = boostLinear (c 0) v := hc.deriv_eq.trans hd
  refine ⟨hs.congr_of_eventuallyEq hc,?_,?_,?_⟩
  · intro j
    have he : curveAcc f j t = 0 := ((hc.fun_comp (fun z => z j)).iteratedDeriv_eq 2).trans (ha j)
    simp only [he,hgamma i _ hx,zero_mul,Finset.sum_const_zero,add_zero]
  · rw [hd',hmetric i _ hx,boost_inner]
  · unfold OrthonormalCoframe.IsFutureDirected
    rw [hclock i _ hx,hd']
    exact translate_future c hv hn

include hcoord hsource hmetric hclock hgamma in
theorem projected_leg (o : B) (x v : V) (hv : 0 < v 0)
    (hn : ηprod v v ≤ 0) (hw : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ wedge) :
    A.CausalLeg (projectLift o x) (projectLift o (x + v)) := by
  let γ := fun t : ℝ => projectLift o (x + t • v)
  have h0 : γ 0 = projectLift o x := by simp [γ]
  have h1 : γ 1 = projectLift o (x + v) := by simp [γ]
  have hc (t) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt γ t :=
    (project_continuous o (hw t ht)).comp (f := fun s : ℝ => x + s • v)
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have h := projected_jet A hcoord hsource hmetric hclock hgamma o x v hv hn
  rcases hn.lt_or_eq with hneg|heq
  · refine Or.inl ⟨γ,0,1,zero_lt_one,h0,h1,fun t ht => ⟨hc t ht,fun i hi => ?_⟩⟩
    obtain ⟨hs,_,he,hf⟩ := h t (hw t ht) i hi
    exact ⟨hs.of_le (by norm_num),he.trans_lt hneg,hf⟩
  · refine Or.inr ⟨γ,0,1,zero_lt_one,h0,h1,fun t ht => ⟨hc t ht,fun i hi => ?_⟩⟩
    obtain ⟨hs,hg,he,hf⟩ := h t (hw t ht) i hi
    exact ⟨hs,hg,he.trans heq,hf⟩

end
end PseudoRiemannian.Penrose.Milne
