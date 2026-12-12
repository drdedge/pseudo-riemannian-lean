import PseudoRiemannian.Examples.FLRWExact
import PseudoRiemannian.Examples.FLRWDust

/-! # The future endpoint of the two dust FLRW normal rays

Cosmic time approaches zero, and the Ricci contraction with the comoving
unit vector diverges. The absence of an endpoint in the given spacetime
already follows from the limit of cosmic time alone.
-/

namespace PseudoRiemannian.Penrose.FLRWWitness
open Set Filter Topology

/-- Cosmic time tends to zero through strictly negative values. -/
theorem sphereRay_time_tendsto (s : S2) (b : Bool) :
    Tendsto (fun r => (sphereRay s b r).1 0) (𝓝[<] (3 / 5 : ℝ)) (𝓝[<] 0) := by
  have hc : Continuous rayRoot := by
    unfold rayRoot
    exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))
  have hz : rayRoot (3 / 5) = 0 := by
    unfold rayRoot
    rw [show (1 - 5 * (3 / 5) / 3 : ℝ) = 0 by norm_num, Real.zero_rpow (by norm_num)]
  have hlim : Tendsto rayRoot (𝓝[<] (3 / 5 : ℝ)) (𝓝 0) := by
    rw [← hz]
    exact hc.continuousWithinAt
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (fun r => mem_dom (sphereRay s b r))⟩
  have hneg : Tendsto (fun r => -(rayRoot r ^ 3)) (𝓝[<] (3 / 5 : ℝ)) (𝓝 0) := by
    simpa using (hlim.pow 3).neg
  apply hneg.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (sphereRay_time s b hr).symm

/-- The comoving Ricci contraction at any event is half the dust density. -/
theorem flrw_comoving_ricci (p : FM) :
    flrw.ricciAt p (W0.field p) = 2 / (3 * (p.1 0) ^ 2) := by
  rw [flrw_ricci_dust, flrw_comoving_unit]
  ring

/-- Both rays encounter unbounded comoving Ricci curvature in finite affine time. -/
theorem sphereRay_comoving_ricci_tendsto (s : S2) (b : Bool) :
    Tendsto (fun r => flrw.ricciAt (sphereRay s b r) (W0.field (sphereRay s b r)))
      (𝓝[<] (3 / 5 : ℝ)) atTop := by
  have ht := (tendsto_nhdsWithin_iff.mp (sphereRay_time_tendsto s b)).1
  have hd : Tendsto (fun r => (3 / 2 : ℝ) * (sphereRay s b r).1 0 ^ 2)
      (𝓝[<] (3 / 5 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r => ?_⟩
    · simpa using (ht.pow 2).const_mul (3 / 2 : ℝ)
    · have hx : (sphereRay s b r).1 0 < 0 := mem_dom _
      exact mul_pos (by norm_num : (0 : ℝ) < 3 / 2) (sq_pos_of_ne_zero hx.ne)
  apply hd.inv_tendsto_nhdsGT_zero.congr'
  exact .of_forall fun r => by
    change ((3 / 2 : ℝ) * (sphereRay s b r).1 0 ^ 2)⁻¹ =
      flrw.ricciAt (sphereRay s b r) (W0.field (sphereRay s b r))
    rw [flrw_comoving_ricci]
    ring

/-- There is no endpoint in this manifold, even if only a left limit is required. -/
theorem sphereRay_no_endpoint (s : S2) (b : Bool) (p : FM) :
    ¬ Tendsto (sphereRay s b) (𝓝[<] (3 / 5 : ℝ)) (𝓝 p) := by
  intro hp
  have hc : Continuous (fun q : FM => q.1 0) := (continuous_apply 0).comp continuous_subtype_val
  have he : p.1 0 = 0 := tendsto_nhds_unique ((hc.tendsto p).comp hp)
    (tendsto_nhdsWithin_iff.mp (sphereRay_time_tendsto s b)).1
  exact (show p.1 0 < 0 from mem_dom p).ne he

/-- Failure of continuation with the same endpoint convention as the Penrose theorem. -/
theorem sphereRay_no_continuation (s : S2) (b : Bool) :
    ¬ ∃ η : ℝ → FM, (∀ r ∈ Icc 0 (3 / 5), flrw.FutureNullGeodesicAt W0 η r) ∧
      EqOn η (sphereRay s b) (Ico 0 (3 / 5)) := by
  rintro ⟨η, hg, he⟩
  have hc := (hg (3 / 5) ⟨by norm_num, le_rfl⟩).1.continuousAt
  apply sphereRay_no_endpoint s b (η (3 / 5))
  apply (hc.continuousWithinAt (s := Iio (3 / 5))).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 5))] with r hr hr0
  exact he ⟨le_of_lt hr0, hr⟩

end PseudoRiemannian.Penrose.FLRWWitness
