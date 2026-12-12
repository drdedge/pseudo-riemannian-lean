import PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetimeLifetime
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Positive affine rescaling of incomplete null rays

Changing the scale of the initial velocity changes the affine lifetime
by the reciprocal factor. A continuation at the new endpoint would,
under inverse rescaling, continue the original ray.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

private theorem accel_mul_left (f : ℝ → ℝ) (r t : ℝ) :
    iteratedDeriv 2 (fun u => f (r * u)) t = r ^ 2 * iteratedDeriv 2 f (r * t) := by
  have h : deriv (fun u => f (r * u)) = fun u => r * deriv f (r * u) :=
    funext fun u => deriv_comp_mul_left r f u
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, h, deriv_const_mul_field,
    deriv_comp_mul_left r (deriv f), smul_eq_mul, pow_two, mul_assoc]

private theorem geodesic_mul_left {n : ℕ} {g : MetricField n} {c : ℝ → Fin n → ℝ}
    {r t : ℝ} (h : g.IsGeodesicAt c (r * t)) :
    g.IsGeodesicAt (fun u => c (r * u)) t := by
  have hv (μ : Fin n) : curveVel (fun u => c (r * u)) μ t = r * curveVel c μ (r * t) :=
    deriv_comp_mul_left r (fun u => c u μ) t
  intro lam
  have ha : curveAcc (fun u => c (r * u)) lam t = r ^ 2 * curveAcc c lam (r * t) :=
    accel_mul_left (fun u => c u lam) r t
  rw [ha]
  simp only [hv]
  have he (a b d : ℝ) : a * (r * b) * (r * d) = r ^ 2 * (a * b * d) := by ring
  simp only [he, ← Finset.mul_sum, ← mul_add, h lam, mul_zero]

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}

/-- Positive linear changes of parameter preserve directed affine null arcs. -/
theorem NullArc.rescale {γ : ℝ → M} {a b : ℝ} (h : A.NullArc γ a b)
    {r : ℝ} (hr : 0 < r) : A.NullArc (fun t => γ (r * t)) (a / r) (b / r) := by
  intro t ht
  have ht' : r * t ∈ Icc a b := by
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hr).mp ht.1, (le_div_iff₀ hr).mp ht.2⟩
  obtain ⟨hcont, hcharts⟩ := h (r * t) ht'
  have hlin : ContDiffAt ℝ 2 (fun u : ℝ => r * u) t := contDiffAt_const.mul contDiffAt_id
  refine ⟨hcont.comp (f := fun u : ℝ => r * u) hlin.continuousAt, fun i hi => ?_⟩
  obtain ⟨hc, hg, hn, hf⟩ := hcharts i hi
  let c := A.coord i ∘ γ
  refine ⟨hc.comp (f := fun u : ℝ => r * u) t hlin,
    geodesic_mul_left (r := r) (t := t) (c := c) hg, ?_⟩
  change (A.atlas.chart i).IsNull (c (r * t)) (deriv (fun u => c (r * u)) t) ∧
    (A.coframe i).IsFutureDirected (c (r * t)) (deriv (fun u => c (r * u)) t)
  rw [deriv_comp_mul_left r c]
  exact ⟨hn.smul r, hf.smul hr⟩

/-- Multiplying the initial velocity by a positive scalar divides the affine
lifetime by the same scalar, preserving nonextendibility at the endpoint. -/
theorem IncompleteFrom.rescale {p : M} {i : ι} {v : Fin 4 → ℝ} {T : ℝ}
    (h : A.IncompleteFrom p i v T) {r : ℝ} (hr : 0 < r) :
    A.IncompleteFrom p i (r • v) (T / r) := by
  obtain ⟨γ, hp, hd, ha, hmax⟩ := h
  refine ⟨fun t => γ (r * t), by simpa only [mul_zero] using hp, ?_, ?_, ?_⟩
  · exact hd.scomp_of_eq 0 (hasDerivAt_const_mul r) (mul_zero r).symm
  · intro t ht
    have ht' : r * t ∈ Ico 0 T :=
      ⟨mul_nonneg hr.le ht.1, by rw [mul_comm]; exact (lt_div_iff₀ hr).mp ht.2⟩
    simpa only [zero_div, mul_div_cancel_left₀ t hr.ne'] using (ha _ ht').rescale hr
  · rintro ⟨η, hη, heq⟩
    apply hmax
    refine ⟨fun t => η (r⁻¹ * t), ?_, ?_⟩
    · simpa only [zero_div, zero_mul, div_inv_eq_mul, div_mul_cancel₀ _ hr.ne'] using
        hη.rescale (inv_pos.mpr hr)
    · intro t ht
      have ht' : r⁻¹ * t ∈ Ico 0 (T / r) := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact ⟨div_nonneg ht.1 hr.le, (div_lt_div_iff_of_pos_right hr).mpr ht.2⟩
      exact (heq ht').trans (congrArg γ (mul_inv_cancel_left₀ hr.ne' t))

end PseudoRiemannian.Penrose.SpacetimeAtlas
