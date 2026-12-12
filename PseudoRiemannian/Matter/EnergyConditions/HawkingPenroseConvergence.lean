import PseudoRiemannian.Matter.EnergyConditions.ClassicalRicci

/-!
# Timelike convergence on the causal cone

In each Lorentzian tangent fibre the timelike cone is dense in the causal cone.
Fibrewise continuity of the Ricci contraction therefore extends timelike
Ricci convergence to every causal vector, including null vectors.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set Filter MetricField
open scoped ContDiff Manifold Topology

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M)

/-- Ricci curvature is nonnegative on every timelike tangent vector. -/
def TimelikeRicciConvergence : Prop :=
  ∀ (p : M) (v : TangentSpace I p), g.form p v v < 0 → 0 ≤ g.ricciAt p v

/-- With the base point fixed, the Ricci contraction is continuous in the tangent vector. -/
theorem continuous_ricciAt (p : M) : Continuous (g.ricciAt p) := by
  let e := chartAt V p
  let A := g.chart e (IsManifold.chart_mem_maximalAtlas p)
  let w : TangentSpace I p →L[ℝ] V := mfderiv I I e p
  change Continuous (fun v : TangentSpace I p =>
    ∑ i, ∑ j, A.ricci i j (e p) * w v i * w v j)
  have hcoord (i : Fin 4) : Continuous (fun v : TangentSpace I p => w v i) :=
    (continuous_apply i).comp w.continuous
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (hcoord i)).mul (hcoord j)

private theorem exists_timelike_tangent (hg : LorentzSignature g.form) (p : M) :
    ∃ w : TangentSpace I p, g.form p w w < 0 := by
  obtain ⟨L, hL⟩ := hg p
  let e : V := Pi.single 0 1
  refine ⟨L.symm e, ?_⟩
  rw [hL, L.apply_symm_apply]
  simp only [e, Pi.single_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sigDiag_zero]
  norm_num

/-- The causal cone in each Lorentzian tangent fibre is the closure of its timelike cone. -/
theorem closure_timelike_tangent (hg : LorentzSignature g.form) (p : M) :
    closure {v : TangentSpace I p | g.form p v v < 0} =
      {v : TangentSpace I p | g.form p v v ≤ 0} := by
  apply subset_antisymm
  · have hquad : Continuous (fun v : TangentSpace I p => g.form p v v) := by
      let B : V →L[ℝ] V →L[ℝ] ℝ := g.form p
      change Continuous (fun v : V => B v v)
      exact B.continuous.clm_apply (continuous_id : Continuous (id : V → V))
    apply closure_minimal _ (isClosed_le hquad continuous_const)
    intro v hv
    exact (show g.form p v v < 0 from hv).le
  · intro v hv
    obtain ⟨w, hw⟩ := g.exists_timelike_tangent hg p
    obtain ⟨u, hu, hvu⟩ : ∃ u : TangentSpace I p, g.form p u u < 0 ∧ g.form p v u ≤ 0 := by
      by_cases h : g.form p v w ≤ 0
      · exact ⟨w, hw, h⟩
      · refine ⟨-w, ?_, ?_⟩
        · simpa only [map_neg, neg_apply, neg_neg] using hw
        · rw [map_neg]
          exact neg_nonpos.mpr (lt_of_not_ge h).le
    have hcont : Continuous (fun t : ℝ => v + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ => v + t • u) (𝓝[>] 0) (𝓝 v) := by
      have hzero : ContinuousWithinAt (fun t : ℝ => v + t • u) (Ioi 0) 0 :=
        hcont.continuousWithinAt
      simpa only [ContinuousWithinAt, zero_smul, add_zero] using hzero
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : 0 < t := ht
    change g.form p (v + t • u) (v + t • u) < 0
    calc
      g.form p (v + t • u) (v + t • u) =
          g.form p v v + (2 * t) * g.form p v u + (t * t) * g.form p u u := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.symm p u v]
        ring
      _ < 0 := add_neg_of_nonpos_of_neg
        (add_nonpos hv (mul_nonpos_of_nonneg_of_nonpos (by positivity) hvu))
        (mul_neg_of_pos_of_neg (mul_pos ht' ht') hu)

/-- Timelike Ricci convergence extends to every causal tangent vector. -/
theorem TimelikeRicciConvergence.nonneg_on_causal {g : C4Metric M}
    (h : g.TimelikeRicciConvergence) (hg : LorentzSignature g.form) {p : M}
    {v : TangentSpace I p} (hv : g.form p v v ≤ 0) : 0 ≤ g.ricciAt p v := by
  have hm : v ∈ closure {w : TangentSpace I p | g.form p w w < 0} := by
    rw [g.closure_timelike_tangent hg p]
    exact hv
  exact closure_minimal (fun w hw => h p w hw)
    (isClosed_le continuous_const (g.continuous_ricciAt p)) hm

/-- The timelike convergence hypothesis of Hawking–Penrose implies null Ricci convergence. -/
theorem TimelikeRicciConvergence.toNullRicciConvergence {g : C4Metric M}
    (h : g.TimelikeRicciConvergence) (hg : LorentzSignature g.form) : g.NullRicciConvergence :=
  fun _ _ hv => h.nonneg_on_causal hg hv.le

end PseudoRiemannian.Penrose.C4Metric
