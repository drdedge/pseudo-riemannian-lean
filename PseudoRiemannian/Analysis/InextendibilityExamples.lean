import PseudoRiemannian.Analysis.InextendibilityCurvatureOperator
import PseudoRiemannian.Examples.AddYourOwnMetric

/-!
# The endpoint-extension notion is not vacuous

Two sanity checks for `C2EndpointExtension` (`Analysis/Inextendibility.lean`):

* `C2EndpointExtension.ofTendstoInterior`: a curve converging to an interior point of a `C²`
  chart has an endpoint extension (the identity transition).
* `schwarzschild_horizon_C2EndpointExtension`: the ingoing radial null curve of Schwarzschild,
  written in Schwarzschild coordinates and parametrised by `r ↓ 2M`, leaves the Schwarzschild
  chart domain (`r = 2M` is excluded and `t → +∞`), yet it **does** have a `C²` endpoint
  extension: the ingoing Eddington–Finkelstein chart of `Examples/AddYourOwnMetric.lean`. This is
  a coordinate singularity / incomplete chart domain that the notion correctly does *not* flag,
  in contrast with the Kerr ring (`Solutions/KerrGeodesicsRing.lean`).

This module imports the tutorial example, which the root umbrella deliberately does not import;
it is built and audited through `PseudoRiemannian.Test.Audit`.
-/

namespace PseudoRiemannian

open scoped Topology
open Filter IngoingEF

/-- A curve converging to an interior point of a `C²` chart has a `C²` endpoint extension,
given by the identity transition. -/
def C2EndpointExtension.ofTendstoInterior {n : ℕ} {ι : Type*} {g : MetricField n}
    (hg : g.IsSmooth 2) {γ : ι → Fin n → ℝ} {l : Filter ι} {p : Fin n → ℝ} (hp : p ∈ g.domain)
    (hγ : Tendsto γ l (𝓝 p)) : C2EndpointExtension g γ l where
  target := g
  target_smooth := hg
  chart := ChartTransition.refl g
  eventually_mem := hγ (g.isOpen_domain.mem_nhds hp)
  endpoint := p
  endpoint_mem := hp
  tendsto_endpoint := hγ

namespace InextendibilityExamples

private theorem contDiff_coord' {k : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ k (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

/-- Ingoing Eddington–Finkelstein time as a function of Schwarzschild coordinates:
`v = t + r + 2M log |r - 2M|`. -/
noncomputable def eddingtonTime (M : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 0 + x 1 + 2 * M * Real.log (x 1 - 2 * M)

/-- The coordinate change `(t, r, θ, φ) ↦ (v, r, θ, φ)` from Schwarzschild to ingoing EF. -/
noncomputable def schwarzschildToEF (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update x 0 (eddingtonTime M x)

theorem schwarzschildToEF_apply (M : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    schwarzschildToEF M x i = if i = 0 then eddingtonTime M x else x i := by
  simp [schwarzschildToEF, Function.update_apply]

private theorem r_sub_ne_zero {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    x 1 - 2 * M ≠ 0 := by
  obtain ⟨hr, hF, -⟩ := hx
  intro h
  apply hF
  rw [show 2 * M = x 1 by linarith, div_self hr.ne']
  ring

private noncomputable def radialPart (M s : ℝ) : ℝ := s + 2 * M * Real.log (s - 2 * M)

private theorem hasDerivAt_radialPart {M r : ℝ} (hr : r ≠ 0) (hne : r - 2 * M ≠ 0) :
    HasDerivAt (radialPart M) ((1 - 2 * M / r)⁻¹) r := by
  have h1 : HasDerivAt (fun s : ℝ => s - 2 * M) 1 r := by
    simpa using (hasDerivAt_id r).sub_const (2 * M)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s - 2 * M)) (1 / (r - 2 * M)) r :=
    HasDerivAt.log h1 hne
  have h3 := HasDerivAt.add (hasDerivAt_id' r) (HasDerivAt.const_mul (2 * M) h2)
  convert h3 using 1
  · funext s
    simp [radialPart]
  have hF : 1 - 2 * M / r = (r - 2 * M) / r := by field_simp
  rw [hF, inv_div]
  field_simp
  ring

private theorem partialDeriv_eddingtonTime {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (eddingtonTime M) x =
      (if (0 : Fin 4) = μ then 1 else 0) +
        (if (1 : Fin 4) = μ then (1 - 2 * M / x 1)⁻¹ else 0) := by
  have hφ := hasDerivAt_radialPart (M := M) hx.1.ne' (r_sub_ne_zero hx)
  have hfun : eddingtonTime M = fun y : Fin 4 → ℝ => y 0 + radialPart M (y 1) := by
    funext y
    simp only [eddingtonTime, radialPart]
    ring
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
  have hd1' : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => radialPart M (y 1)) x :=
    DifferentiableAt.comp (g := radialPart M) x hφ.differentiableAt hd1'
  rw [hfun, partialDeriv_add μ hd0 hd1, partialDeriv_coord μ 0 x,
    partialDeriv_comp_coord_of_hasDerivAt μ 1 hφ]

/-- The Jacobian of the Schwarzschild-to-EF map. -/
theorem jacobian_schwarzschildToEF {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    jacobian (schwarzschildToEF M) x =
      Matrix.of fun α μ =>
        if α = 0 then
          (if (0 : Fin 4) = μ then 1 else 0) +
            (if (1 : Fin 4) = μ then (1 - 2 * M / x 1)⁻¹ else 0)
        else if α = μ then 1 else 0 := by
  ext α μ
  simp only [jacobian, Matrix.of_apply, schwarzschildToEF_apply]
  by_cases hα : α = 0
  · subst hα
    simp only [ite_true]
    exact partialDeriv_eddingtonTime hx μ
  · simp only [hα, ite_false]
    exact partialDeriv_coord μ α x

/-- The coordinate change from Schwarzschild to ingoing EF coordinates on `schwarzschildDomain`
(both `r > 2M` and `0 < r < 2M`). It is an isometry: `g_Schw = Jᵀ (g_EF ∘ Φ) J`. -/
noncomputable def schwarzschildToEFTransition (M : ℝ) :
    ChartTransition (schwarzschild M) (efMetric M) where
  toFun := schwarzschildToEF M
  overlap := schwarzschildDomain M
  isOpen_overlap := isOpen_schwarzschildDomain M
  subset_domain := fun _ hx => hx
  mapsTo := fun x hx => by
    show 0 < schwarzschildToEF M x 1 ∧ Real.sin (schwarzschildToEF M x 2) ≠ 0
    simp only [schwarzschildToEF_apply]
    exact ⟨hx.1, hx.2.2⟩
  smooth := by
    refine contDiffOn_pi.2 fun i => ?_
    simp only [schwarzschildToEF_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true, eddingtonTime]
      exact ((contDiff_coord' 0).contDiffOn.add (contDiff_coord' 1).contDiffOn).add
        (contDiffOn_const.mul (ContDiffOn.log ((contDiff_coord' 1).contDiffOn.sub contDiffOn_const)
          fun y hy => r_sub_ne_zero hy))
    · simp only [hi, ite_false]
      exact (contDiff_coord' i).contDiffOn
  det_ne_zero := fun x hx => by
    rw [jacobian_schwarzschildToEF hx, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  isometry := fun x hx => by
    have hF : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
    rw [jacobian_schwarzschildToEF hx]
    ext μ ν
    simp only [efMetric_val, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      schwarzschild, DiagonalMetric.toMetricField_val_apply]
    fin_cases μ <;> fin_cases ν <;> simp [efMatrix, schwarzschildToEF_apply]
    all_goals rw [show 2 * M / x 1 - 1 = -(1 - 2 * M / x 1) by ring]
    all_goals first
      | (rw [neg_mul, mul_inv_cancel₀ hF]; ring1)
      | (rw [mul_neg, inv_mul_cancel₀ hF]; ring1)
      | (left; rw [mul_neg, inv_mul_cancel₀ hF]; ring1)

/-- The ingoing radial null curve of Schwarzschild in Schwarzschild coordinates, parametrised by
`r`: `t = v₀ - r - 2M log |r - 2M|`. -/
noncomputable def ingoingRadialCurve (M v₀ θ₀ φ₀ : ℝ) (r : ℝ) : Fin 4 → ℝ :=
  ![v₀ - r - 2 * M * Real.log (r - 2 * M), r, θ₀, φ₀]

/-- **A coordinate singularity is extendible.** As `r ↓ 2M` the ingoing radial null curve leaves
the Schwarzschild chart domain (`r = 2M` is excluded, `t → +∞`), but it has a `C²` endpoint
extension: the ingoing Eddington–Finkelstein chart, where it converges to `(v₀, 2M, θ₀, φ₀)`. -/
theorem schwarzschild_horizon_C2EndpointExtension {M v₀ θ₀ φ₀ : ℝ} (hM : 0 < M)
    (hθ : Real.sin θ₀ ≠ 0) :
    Nonempty (C2EndpointExtension (schwarzschild M) (ingoingRadialCurve M v₀ θ₀ φ₀)
      (𝓝[>] (2 * M))) := by
  have himg : ∀ r, schwarzschildToEF M (ingoingRadialCurve M v₀ θ₀ φ₀ r) = ![v₀, r, θ₀, φ₀] := by
    intro r
    funext i
    fin_cases i <;> simp [schwarzschildToEF_apply, ingoingRadialCurve, eddingtonTime]
    ring
  refine ⟨{
    target := efMetric M
    target_smooth := efMetric_isSmooth M 2
    chart := schwarzschildToEFTransition M
    eventually_mem := ?_
    endpoint := ![v₀, 2 * M, θ₀, φ₀]
    endpoint_mem := ?_
    tendsto_endpoint := ?_ }⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hr0 : 0 < r := by linarith
    refine ⟨hr0, ?_, hθ⟩
    show 1 - 2 * M / r ≠ 0
    intro h
    rw [sub_eq_zero, eq_div_iff hr0.ne'] at h
    linarith
  · show 0 < 2 * M ∧ Real.sin θ₀ ≠ 0
    exact ⟨by linarith, hθ⟩
  · show Tendsto (fun r => schwarzschildToEF M (ingoingRadialCurve M v₀ θ₀ φ₀ r))
      (𝓝[>] (2 * M)) (𝓝 ![v₀, 2 * M, θ₀, φ₀])
    simp_rw [himg]
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds

/-- Along the same curve the Kretschmann scalar converges (to its finite horizon value), as it
must for any curve with a `C²` endpoint extension; the endpoint lemma gives no obstruction. -/
theorem schwarzschild_horizon_kretschmann_converges {M v₀ θ₀ φ₀ : ℝ} (hM : 0 < M)
    (hθ : Real.sin θ₀ ≠ 0) :
    ∃ K₀ : ℝ, Tendsto (fun r => (schwarzschild M).kretschmann (ingoingRadialCurve M v₀ θ₀ φ₀ r))
      (𝓝[>] (2 * M)) (𝓝 K₀) := by
  obtain ⟨E⟩ := schwarzschild_horizon_C2EndpointExtension (v₀ := v₀) (φ₀ := φ₀) hM hθ
  exact ⟨_, (kretschmannInvariant 4).tendsto_of_extension E⟩

end InextendibilityExamples

end PseudoRiemannian
