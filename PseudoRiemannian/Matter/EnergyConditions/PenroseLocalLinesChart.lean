import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData

/-! # Timelike curves in a regular supplementary chart -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart) (H : D.ChartMetric) (K : D.ChartTime H)

private theorem inner_matrix_form (g : MetricField 4) (x v w : V) :
    g.inner x v w = v ⬝ᵥ (g.val x *ᵥ w) := by
  simp only [MetricField.inner,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic form of the new chart is the old one on the
forward image of tangent vectors. -/
theorem inner_forward {i : ι} {y : V} (hy : y ∈ D.e.source)
    (hi : D.e y ∈ (A.coord i).source) (v w : V) :
    let J := jacobian (A.coord i ∘ D.e) y
    H.g.inner y v w = (A.atlas.chart i).inner (A.coord i (D.e y)) (J *ᵥ v) (J *ᵥ w) := by
  intro J
  rw [inner_matrix_form,inner_matrix_form,H.iso i y hy hi,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- A C¹ chart representative in an old chart is C¹ in the new one. -/
theorem new_chart_regular {γ : ℝ → M} {t : ℝ} {i : ι} (hc : ContinuousAt γ t)
    (hi : γ t ∈ (A.coord i).source) (ht : γ t ∈ D.e.target)
    (h1 : ContDiffAt ℝ 1 (A.coord i ∘ γ) t) :
    ContDiffAt ℝ 1 (D.e.symm ∘ γ) t := by
  let e := A.coord i
  have hx : e.symm (e (γ t)) ∈ D.e.target := by rw [e.left_inv hi]; exact ht
  have h2 := (D.backward i _ (e.map_source hi) hx).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  apply (h2.comp t h1).congr_of_eventuallyEq
  filter_upwards [hc (e.open_source.mem_nhds hi)] with s hs
  exact congrArg D.e.symm (e.left_inv hs).symm

/-- The derivative of an old representative is the pushforward of the
new representative's velocity. -/
theorem velocity_forward {γ : ℝ → M} {t : ℝ} {i : ι} (hc : ContinuousAt γ t)
    (hi : γ t ∈ (A.coord i).source) (ht : γ t ∈ D.e.target)
    (h1 : ContDiffAt ℝ 1 (D.e.symm ∘ γ) t) :
    let c := D.e.symm ∘ γ
    deriv (A.coord i ∘ γ) t = jacobian (A.coord i ∘ D.e) (c t) *ᵥ deriv c t := by
  intro c
  let f := A.coord i ∘ D.e
  have he : (A.coord i ∘ γ) =ᶠ[𝓝 t] f ∘ c := by
    filter_upwards [hc (D.e.open_target.mem_nhds ht)] with s hs
    exact congrArg (A.coord i) (D.e.right_inv hs).symm
  have hx : D.e (c t) ∈ (A.coord i).source := by
    change D.e (D.e.symm (γ t)) ∈ (A.coord i).source
    rw [D.e.right_inv ht]
    exact hi
  have hf : DifferentiableAt ℝ f (c t) :=
    (D.forward i _ (D.e.map_target ht) hx).1.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ c t := h1.differentiableAt (by norm_num)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [(hcomp.congr_of_eventuallyEq he).deriv]
  ext a
  have hfa : DifferentiableAt ℝ (fun y => f y a) (c t) := differentiableAt_pi.mp hf a
  have hcmp := hfa.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [(hasDerivAt_pi.mp hcomp a).unique hcmp]
  have hv : deriv c t = ∑ μ, deriv c t μ • Pi.single μ (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

/-- Future timelike curves of the original atlas pass both cone tests
in the supplementary chart. -/
theorem future_in_chart {γ : ℝ → M} {t : ℝ} (h : A.FutureTimelikeAt γ t)
    (ht : γ t ∈ D.e.target) :
    let c := D.e.symm ∘ γ
    ContDiffAt ℝ 1 c t ∧ H.g.IsTimelike (c t) (deriv c t) ∧
      K.frame.IsFutureDirected (c t) (deriv c t) := by
  intro c
  obtain ⟨i,hi⟩ := A.cover (γ t)
  obtain ⟨h1,hn,hf⟩ := h.2 i hi
  have hs := D.new_chart_regular h.1 hi ht h1
  have hy : c t ∈ D.e.source := D.e.map_target ht
  have he : D.e (c t) = γ t := D.e.right_inv ht
  have hx : D.e (c t) ∈ (A.coord i).source := he.symm ▸ hi
  let J := jacobian (A.coord i ∘ D.e) (c t)
  have hd : deriv (A.coord i ∘ γ) t = J *ᵥ deriv c t := D.velocity_forward h.1 hi ht hs
  have hneg : (A.atlas.chart i).IsTimelike (A.coord i (D.e (c t))) (J *ᵥ deriv c t) := by
    rw [he,← hd]
    exact hn
  have hpos : (A.coframe i).IsFutureDirected (A.coord i (D.e (c t))) (J *ᵥ deriv c t) := by
    rw [he,← hd]
    exact hf
  refine ⟨hs,?_,K.future i _ hy hx _ hneg hpos⟩
  unfold MetricField.IsTimelike
  rw [D.inner_forward H hy hx]
  exact hneg

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
