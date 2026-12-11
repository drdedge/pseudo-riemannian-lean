import PseudoRiemannian.Matter.EnergyConditions.PenroseScreen
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenBoundary
import PseudoRiemannian.Matter.EnergyConditions.PenroseIndex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tracing the two linear-profile variation integrals

At every point use the tidal form of an actual orthonormal screen for the
null tangent. The auxiliary null vector and screen may be in any covering
chart at that point. The Ricci contraction is chart independent.
-/

namespace PseudoRiemannian.Penrose

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

local notation "V" => (Fin 4 → ℝ)

/-- A description of both tidal coefficients, with respect to one common
orthonormal screen perpendicular to two transverse null vectors. -/
def SplitAtlas.TidalAt (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (t : ℝ)
    (q : Fin 2 → ℝ) : Prop :=
  ∃ (j : ι) (l : V) (E : Fin 2 → V), γ t ∈ (A.coord j).source ∧
    let g := A.atlas.chart j
    let x := A.coord j (γ t)
    let k := deriv (A.coord j ∘ γ) t
    g.IsNull x l ∧ g.inner x k l ≠ 0 ∧
    (∀ i, g.inner x k (E i) = 0) ∧ (∀ i, g.inner x l (E i) = 0) ∧
    (∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) ∧
    (∀ i, q i = g.screenTidal x k (E i) (E i))

theorem NullData.Segment.tidal_trace {K : Type*} {N : NullData A K} {a : K}
    {γ : ℝ → ℝ × X} {T t : ℝ} (h : N.Segment a γ T) (ht : t ∈ Icc 0 T)
    {q : Fin 2 → ℝ} (hq : A.TidalAt γ t q) :
    (∑ i, q i) = A.ricciAlong γ t := by
  obtain ⟨j,l,E,hj,hl,hkl,hkE,hlE,hE,he⟩ := hq
  have hx := (A.coord j).map_source hj
  rw [A.target] at hx
  rw [h.ricciAlong_eq ht j hj, Function.comp_apply,
    (A.atlas.chart j).ricci_eq_screenTidal hx (A.atlas.smooth_chart j) _ l E
      ((h.2.2 t ht).2 j hj).2.2.1 hl hkl hkE hlE hE]
  exact Finset.sum_congr rfl fun i _ => he i

private theorem trace_integrals {T θ : ℝ} (ht : 0 ≤ T)
    (R : ℝ → ℝ) (q B : Fin 2 → ℝ → ℝ)
    (hq : ∀ i, ContinuousOn (q i) (Icc 0 T)) (hB : ∀ i, ContDiff ℝ 1 (B i))
    (hRic : ∀ t ∈ Icc 0 T, (∑ i, q i t) = R t)
    (h0 : (∑ i, B i 0) = -(θ * T ^ 2)) (he : ∀ i, B i T = 0) :
    (∑ i, ∫ t in (0 : ℝ)..T, 1 - (T - t) ^ 2 * q i t + deriv (B i) t) =
      tracedIndexForm R T θ (fun t => T - t) := by
  let p (i : Fin 2) (t : ℝ) := 1 - (T - t)^2 * q i t
  have hp (i : Fin 2) : ContinuousOn (p i) (Icc 0 T) :=
    continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).pow 2).mul (hq i))
  have split (i : Fin 2) : (∫ t in (0 : ℝ)..T, p i t + deriv (B i) t) =
      (∫ t in (0 : ℝ)..T, p i t) - B i 0 := by
    have hInt := ((hB i).continuous_deriv le_rfl).intervalIntegrable
      (μ := MeasureTheory.volume) 0 T
    rw [intervalIntegral.integral_add ((hp i).intervalIntegrable_of_Icc ht) hInt,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hB i).differentiable (by norm_num) t) hInt,
      he, zero_sub, sub_eq_add_neg]
  change (∑ i, ∫ t in (0 : ℝ)..T, p i t + deriv (B i) t) = _
  simp only [split, Finset.sum_sub_distrib, h0, sub_neg_eq_add]
  have hd (t : ℝ) : deriv (fun u => T - u) t = -1 := ((hasDerivAt_id' t).const_sub T).deriv
  simp only [tracedIndexForm, hd, neg_sq, one_pow, mul_one, sub_zero]
  rw [Fin.sum_univ_two, ← intervalIntegral.integral_add
    ((hp 0).intervalIntegrable_of_Icc ht) ((hp 1).intervalIntegrable_of_Icc ht)]
  apply congrArg (· + θ * T ^ 2)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  change p 0 t + p 1 t = 2 - R t * (T - t) ^ 2
  rw [← hRic t ht', Fin.sum_univ_two]
  unfold p
  ring

namespace Surface.InitialNormals

variable (I : L.InitialNormals) {a : S × Bool} {γ : ℝ → ℝ × X}
  {T : ℝ} {tidal B : Fin 2 → ℝ → ℝ}

/-- Conditions on the two tidal functions and the two longitudinal
primitives. The initial edge has speed T in the ith surface direction,
giving the factor T² in its acceleration. The final edge is fixed. -/
structure ScreenWitness (a : S × Bool) (γ : ℝ → ℝ × X) (T : ℝ)
    (tidal B : Fin 2 → ℝ → ℝ) : Prop where
  tidal_cont : ∀ i, ContinuousOn (tidal i) (Icc 0 T)
  primitive_reg : ∀ i, ContDiff ℝ 1 (B i)
  tidal_at : ∀ t ∈ Icc 0 T, A.TidalAt γ t (fun i => tidal i t)
  start : (∑ i, B i 0) = -(I.expansion a * T ^ 2)
  finish : ∀ i, B i T = 0

theorem integrated_screen_trace (h : I.data.Segment a γ T) (ht : 0 ≤ T)
    (hw : I.ScreenWitness a γ T tidal B) :
    (∑ i, ∫ t in (0 : ℝ)..T, 1 - (T - t)^2 * tidal i t + deriv (B i) t) =
      tracedIndexForm (A.ricciAlong γ) T (I.expansion a) (fun t => T - t) := by
  exact trace_integrals ht _ _ _ hw.tidal_cont hw.primitive_reg
    (fun t hr => h.tidal_trace hr (hw.tidal_at t hr)) hw.start hw.finish

private theorem length_estimate {θ : ℝ} {R : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn R (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ R t)
    (hneg : θ < 0)
    (hsum : (∑ i, ∫ t in (0 : ℝ)..T, 1 - (T - t)^2 * tidal i t + deriv (B i) t) =
      tracedIndexForm R T θ (fun t => T - t))
    (hi : ∀ i, 0 ≤ ∫ t in (0 : ℝ)..T, 1 - (T-t)^2 * tidal i t + deriv (B i) t) :
    T ≤ -2 / θ := by
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hi i)
  rw [hsum] at hh
  have hle := hh.trans (tracedIndexForm_linear_le hT.le hc hn θ)
  apply (le_div_iff_of_neg hneg).mpr
  apply le_of_mul_le_mul_left _ hT
  linarith only [hle]

/-- Only the two geometric second variation inequalities for the single
linear test profile are used. No sign for arbitrary scalar tests is needed. -/
theorem bound_of_screen (hn : A.NullConvergence) (h : I.data.Segment a γ T)
    (ht : 0 < T) {θ : ℝ} (hθ : θ = I.expansion a) (hneg : θ < 0)
    (hw : I.ScreenWitness a γ T tidal B)
    (hi : ∀ i, 0 ≤ ∫ t in (0 : ℝ)..T, 1 - (T-t)^2 * tidal i t + deriv (B i) t) :
    T ≤ -2 / θ := by
  refine length_estimate (tidal := tidal) (B := B) (T := T) (R := A.ricciAlong γ)
    (θ := θ) ht h.continuousOn_ricciAlong (fun _ hr => h.ricciAlong_nonneg hn hr) hneg ?_ hi
  rw [hθ]
  exact I.integrated_screen_trace h ht.le hw

end Surface.InitialNormals

end PseudoRiemannian.Penrose
