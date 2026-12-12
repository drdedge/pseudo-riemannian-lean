import PseudoRiemannian.Solutions.KerrGeodesicsRing

/-!
# The equatorial null geodesic converges to a point of the ring; a `K = 0` witness

Two statements that were prose in earlier rounds of Programme D:

* `kerrEquatorialPN_tendsto_endpoint`: for `a ≠ 0` the explicit ingoing equatorial principal
  null geodesic `kerrEquatorialPN` converges, as the affine parameter increases to `r₀/E`, to the
  point `(t*, 0, π/2, φ*)` of `ℝ⁴`. Here `t*` and `φ*` are the integrals of the (continuous,
  hence integrable) rates over the **closed** interval `[0, r₀/E]`; `Δ(0) = a² > 0` makes the
  rates continuous up to the endpoint. The limit has `Σ = 0`: it lies on the ring, on the
  boundary of the Boyer–Lindquist chart domain. `kerrEquatorialPN_tendsto_ring_point` packages
  this for `M > 0`, `a ≠ 0`, `E > 0`, `r₀ = a²/(4M)`.
* `kerrCancellationCurve_witness`: the curve `θ ↦ (0, a cos θ, θ, 0)`, `θ ↑ π/2`, lies on the
  `K = 0` set `r = a cos θ` inside the chart and approaches the ring. Along it the Kretschmann
  scalar is identically zero, so a Kretschmann-only argument gives nothing, yet the Kerr metric
  admits no `C²` cluster-point or endpoint extension along it (through `tr O³`).

Scope: Boyer–Lindquist chart metric, chart-level extension notions (`C2EndpointExtension`,
`C2ClusterExtension`); convergence is convergence of the coordinate curve in `ℝ⁴`, to a point
outside the chart domain where the BL metric is singular.
-/

namespace PseudoRiemannian

open Filter Set
open scoped Topology

section Endpoint

variable {M a E r₀ : ℝ}

private theorem delta_pos_on_Icc (ha : a ≠ 0) (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {u : ℝ} (hu : u ∈ Icc 0 (r₀ / E)) :
    0 < kerrDelta M a (r₀ + -E * u) := by
  have h1 : u * E ≤ r₀ := (le_div_iff₀ hE).1 hu.2
  have hEu : 0 ≤ E * u := mul_nonneg hE.le hu.1
  rcases (show (0 : ℝ) ≤ r₀ + -E * u by nlinarith).lt_or_eq with h | h
  · exact hΔ _ h (by linarith)
  · rw [← h]
    have ha2 : 0 < a ^ 2 := by positivity
    unfold kerrDelta
    linarith

private theorem continuousOn_timeRate_Icc (ha : a ≠ 0) (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    ContinuousOn (kerrPNTimeRate M a E r₀ (-E)) (Icc 0 (r₀ / E)) := by
  have hnum : Continuous fun u : ℝ => E * ((r₀ + -E * u) ^ 2 + a ^ 2) := by fun_prop
  have hden : Continuous fun u : ℝ => kerrDelta M a (r₀ + -E * u) := by
    unfold kerrDelta; fun_prop
  exact hnum.continuousOn.div hden.continuousOn fun u hu => (delta_pos_on_Icc ha hE hΔ hu).ne'

private theorem continuousOn_phiRate_Icc (ha : a ≠ 0) (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    ContinuousOn (kerrPNPhiRate M a E r₀ (-E)) (Icc 0 (r₀ / E)) := by
  have hden : Continuous fun u : ℝ => kerrDelta M a (r₀ + -E * u) := by
    unfold kerrDelta; fun_prop
  exact continuousOn_const.div hden.continuousOn fun u hu => (delta_pos_on_Icc ha hE hΔ hu).ne'

/-- A primitive of a function continuous on `[0, b]` converges as `s ↑ b`. -/
private theorem tendsto_primitive_nhdsLT {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Icc 0 b)) :
    Tendsto (fun s => ∫ u in (0 : ℝ)..s, f u) (𝓝[<] b) (𝓝 (∫ u in (0 : ℝ)..b, f u)) := by
  have hint : MeasureTheory.IntegrableOn f (uIcc 0 b) := by
    rw [uIcc_of_le hb.le]
    exact hf.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hb.le] at hc
  have hw := hc b ⟨hb.le, le_rfl⟩
  have hmem : Icc 0 b ∈ 𝓝[<] b := mem_of_superset (Ioo_mem_nhdsLT hb) Ioo_subset_Icc_self
  exact (hw.mono_of_mem_nhdsWithin hmem).tendsto

/-- The limit point of the explicit equatorial curve: `(t*, 0, π/2, φ*)`, with `t*`, `φ*` the
integrals of the rates over the closed interval `[0, r₀/E]`. -/
noncomputable def kerrEquatorialPNEndpoint (M a E r₀ : ℝ) : Fin 4 → ℝ :=
  ![∫ u in (0 : ℝ)..(r₀ / E), kerrPNTimeRate M a E r₀ (-E) u, 0, Real.pi / 2,
    ∫ u in (0 : ℝ)..(r₀ / E), kerrPNPhiRate M a E r₀ (-E) u]

/-- The limit point lies on the ring: `Σ = 0` there (so it is not in `kerrDomain`). -/
theorem kerrEquatorialPNEndpoint_sigma (M a E r₀ : ℝ) :
    kerrSigma a (kerrEquatorialPNEndpoint M a E r₀ 1) (kerrEquatorialPNEndpoint M a E r₀ 2) = 0 := by
  show kerrSigma a 0 (Real.pi / 2) = 0
  simp [kerrSigma, Real.cos_pi_div_two]

/-- **The whole coordinate curve converges.** For `a ≠ 0`, `E > 0`, `r₀ > 0` and `Δ > 0` on
`(0, r₀]`, the explicit equatorial principal null geodesic converges in `ℝ⁴`, as the affine
parameter increases to `r₀/E`, to `kerrEquatorialPNEndpoint M a E r₀`. In particular `t(λ)` and
`φ(λ)` converge. -/
theorem kerrEquatorialPN_tendsto_endpoint (ha : a ≠ 0) (hE : 0 < E) (hr₀ : 0 < r₀)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    Tendsto (kerrEquatorialPN M a E r₀) (𝓝[<] (r₀ / E))
      (𝓝 (kerrEquatorialPNEndpoint M a E r₀)) := by
  have hb : 0 < r₀ / E := div_pos hr₀ hE
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact tendsto_primitive_nhdsLT hb (continuousOn_timeRate_Icc ha hE hΔ)
  · have hcont : Continuous fun s : ℝ => r₀ + -E * s := by fun_prop
    have h := (hcont.tendsto (r₀ / E)).mono_left (nhdsWithin_le_nhds (s := Iio (r₀ / E)))
    have h0 : r₀ + -E * (r₀ / E) = 0 := by
      field_simp
      ring
    rw [h0] at h
    exact h
  · exact tendsto_const_nhds
  · exact tendsto_primitive_nhdsLT hb (continuousOn_phiRate_Icc ha hE hΔ)

/-- **Packaged.** For `M > 0`, `a ≠ 0`, `E > 0` and `r₀ = a²/(4M)`, the explicit equatorial null
geodesic (a null geodesic in the chart on `(0, r₀/E)`, `kerr_ring_reached_at_finite_affine_parameter`)
converges as `λ ↑ r₀/E` to a point of `ℝ⁴` with `Σ = 0`, on the ring. -/
theorem kerrEquatorialPN_tendsto_ring_point {M a E : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hE : 0 < E) :
    Tendsto (kerrEquatorialPN M a E (a ^ 2 / (4 * M))) (𝓝[<] (a ^ 2 / (4 * M) / E))
        (𝓝 (kerrEquatorialPNEndpoint M a E (a ^ 2 / (4 * M)))) ∧
      kerrSigma a (kerrEquatorialPNEndpoint M a E (a ^ 2 / (4 * M)) 1)
        (kerrEquatorialPNEndpoint M a E (a ^ 2 / (4 * M)) 2) = 0 := by
  have hr₀ : 0 < a ^ 2 / (4 * M) := by positivity
  have hΔ : ∀ r, 0 < r → r ≤ a ^ 2 / (4 * M) → 0 < kerrDelta M a r := fun r hr hle =>
    kerrDelta_pos_of_lt hM hr.le (lt_of_le_of_lt hle (by
      have ha2 : 0 < a ^ 2 := by positivity
      exact div_lt_div_of_pos_left ha2 (by positivity) (by linarith)))
  exact ⟨kerrEquatorialPN_tendsto_endpoint ha hE hr₀ hΔ, kerrEquatorialPNEndpoint_sigma _ _ _ _⟩

end Endpoint

section Cancellation

/-- A curve on the `K = 0` set `r = a cos θ`: `θ ↦ (0, a cos θ, θ, 0)`. As `θ ↑ π/2` it approaches
the ring. -/
noncomputable def kerrCancellationCurve (a : ℝ) : ℝ → Fin 4 → ℝ :=
  fun θ => ![0, a * Real.cos θ, θ, 0]

/-- **Witness on the Kretschmann-blind set.** For `M ≠ 0`, `a ≠ 0`, as `θ ↑ π/2` the curve
`kerrCancellationCurve a`:
* eventually lies in the Boyer–Lindquist chart, with Kretschmann scalar identically `0`;
* approaches the ring (`Σ → 0`);
* admits no `C²` cluster-point extension and no `C²` endpoint extension.

So the every-approach theorem (`kerr_ring_no_C2_extension`) is non-vacuous exactly where a
Kretschmann-only argument fails. -/
theorem kerrCancellationCurve_witness {M a : ℝ} (hM : M ≠ 0) (ha : a ≠ 0) :
    (∀ᶠ θ in 𝓝[<] (Real.pi / 2), kerrCancellationCurve a θ ∈ kerrDomain M a ∧
        (kerrMetric M a).kretschmann (kerrCancellationCurve a θ) = 0) ∧
      Tendsto (fun θ => kerrSigma a (kerrCancellationCurve a θ 1) (kerrCancellationCurve a θ 2))
        (𝓝[<] (Real.pi / 2)) (𝓝 0) ∧
      IsEmpty (C2ClusterExtension (kerrMetric M a) (kerrCancellationCurve a)
        (𝓝[<] (Real.pi / 2))) ∧
      IsEmpty (C2EndpointExtension (kerrMetric M a) (kerrCancellationCurve a)
        (𝓝[<] (Real.pi / 2))) := by
  set γ := kerrCancellationCurve a with hγdef
  have hc : Tendsto (fun θ => Real.cos (γ θ 2)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left
      (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
    rw [Real.cos_pi_div_two] at h
    exact h
  have hr : Tendsto (fun θ => γ θ 1) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := hc.const_mul a
    rw [mul_zero] at h
    exact h
  have hcos : ∀ᶠ θ in 𝓝[<] (Real.pi / 2), 0 < Real.cos θ := by
    filter_upwards [Ioo_mem_nhdsLT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
      with θ hθ
    exact Real.cos_pos_of_mem_Ioo hθ
  have hS : ∀ᶠ θ in 𝓝[<] (Real.pi / 2), 0 < kerrSigma a (γ θ 1) (γ θ 2) := by
    filter_upwards [hcos] with θ hθ
    show 0 < kerrSigma a (a * Real.cos θ) θ
    have ha2 : 0 < a ^ 2 := by positivity
    have h2 : 0 < a ^ 2 * Real.cos θ ^ 2 := by positivity
    unfold kerrSigma
    nlinarith [sq_nonneg (a * Real.cos θ)]
  obtain ⟨hmem, hSig⟩ := kerr_eventually_mem_domain_of_ring_approach (M := M) ha γ hr hc hS
  refine ⟨?_, hSig, kerr_ring_no_C2_cluster_extension_of_ring_approach hM ha γ hr hc hS,
    kerr_ring_no_C2_extension hM a γ hmem hSig⟩
  filter_upwards [hmem] with θ hx
  refine ⟨hx, ?_⟩
  rw [← kerr_riemannTracePow_two_eq_kretschmann M a hx]
  exact (kerr_invariants_on_cancellation_locus' M a hx rfl).1

end Cancellation

end PseudoRiemannian
