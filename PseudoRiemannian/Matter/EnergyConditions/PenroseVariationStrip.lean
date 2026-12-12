import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationJet

/-!
# A single transverse strip realizes all smooth longitudinal corrections

Let H(r,u,z) be a three-parameter chart map. Replace z by u² b(r) / 2.
This leaves the central curve, the variation field and its covariant
time derivative fixed, and adds exactly b(r)∂zH to the variation
acceleration. When g(∂zH,T) = 1 this realizes the longitudinal corrections
used to obtain the integrated index inequality. Neither immersion nor
nondegeneracy is imposed on the map H.
-/

namespace PseudoRiemannian.Penrose.Variation

open Set Filter
open scoped Topology ContDiff

local notation "P" => (Fin 2 → ℝ)
local notation "Z" => (Fin 3 → ℝ)

noncomputable def bend (b : ℝ → ℝ) (p : P) : Z :=
  ![p 0, p 1, (p 1)^2 * b (p 0) / 2]

private theorem bend_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ 3 (bend b) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 3 (fun p : P => p 0)
    fun_prop
  · change ContDiff ℝ 3 (fun p : P => p 1)
    fun_prop
  · change ContDiff ℝ 3 (fun p : P => (p 1)^2 * b (p 0) / 2)
    have hb' : ContDiff ℝ 3 b := hb.of_le (by simp)
    fun_prop

@[simp] theorem bend_zero (b : ℝ → ℝ) (r : ℝ) : bend b ![r,0] = ![r,0,0] := by
  ext i
  fin_cases i <;> simp [bend]

variable (H : Variation 3 4) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {r u : ℝ}

/-- The corrected two-parameter family. -/
noncomputable def corrected {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) : Variation 2 4 where
  ambient := H.ambient
  domain := (bend b) ⁻¹' H.domain
  isOpen_domain := H.isOpen_domain.preimage (bend_smooth hb).continuous
  point := H.point ∘ bend b
  maps := fun _ h => H.maps h

theorem corrected_regular (hH : H.Regular 3) :
    (H.corrected hb).Regular 3 :=
  fun μ => (hH μ).comp (bend_smooth hb).contDiffOn fun _ h => h

theorem corrected_mem (hp : ![r,0,0] ∈ H.domain) :
    ![r,0] ∈ (H.corrected hb).domain := by
  change bend b ![r,0] ∈ H.domain
  rwa [bend_zero]

private theorem bend_row (b : ℝ → ℝ) (r u : ℝ) :
    HasDerivAt (fun v => bend b ![r,v])
      ((Pi.single 1 1 : Z) + (u * b r) • Pi.single 2 1) u := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [bend, Pi.single_apply] using hasDerivAt_const u r
  · simpa [bend, Pi.single_apply] using hasDerivAt_id' u
  · have h := (((hasDerivAt_id' u).pow 2).mul_const (b r)).div_const 2
    simp [bend]
    convert h using 1
    ring

private theorem slice_partial {f : P → ℝ} (hf : DifferentiableAt ℝ f ![r,u]) :
    HasDerivAt (fun v => f ![r,v]) (partialDeriv 1 f ![r,u]) u :=
  hf.hasFDerivAt.comp_hasDerivAt u (row r u)

private theorem time_partial {f : P → ℝ} (hf : DifferentiableAt ℝ f ![r,u]) :
    HasDerivAt (fun v => f ![v,u]) (partialDeriv 0 f ![r,u]) r :=
  hf.hasFDerivAt.comp_hasDerivAt r (col r u)

private theorem corrected_row (hH : H.Regular 3) (hp : bend b ![r,u] ∈ H.domain)
    (μ : Fin 4) :
    (H.corrected hb).tangent 1 μ ![r,u] =
      H.tangent 1 μ (bend b ![r,u]) + (u * b r) * H.tangent 2 μ (bend b ![r,u]) := by
  have hd := differentiableAt_of_contDiffOn H.isOpen_domain hp (by norm_num) (hH μ)
  have hs := hd.hasFDerivAt.comp_hasDerivAt u (bend_row b r u)
  rw [map_add, map_smul, smul_eq_mul] at hs
  exact (slice_partial (hd.comp _ ((bend_smooth hb).differentiable (by norm_num) ![r,u]))).unique hs

theorem corrected_vel (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain)
    (i : Fin 2) : (H.corrected hb).vel i ![r,0] = H.vel i.castSucc ![r,0,0] := by
  have hm : bend b ![r,0] ∈ H.domain := by rwa [bend_zero]
  ext μ
  fin_cases i
  · have hd := differentiableAt_of_contDiffOn H.isOpen_domain hm (by norm_num) (hH μ)
    have hp' : HasDerivAt (fun t : ℝ => bend b ![t,0]) (Pi.single 0 1 : Z) r := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [Pi.single_apply] using hasDerivAt_id' r
      · simpa [Pi.single_apply] using hasDerivAt_const r (0 : ℝ)
      · simpa [Pi.single_apply] using hasDerivAt_const r (0 : ℝ)
    have he := hd.hasFDerivAt.comp_hasDerivAt r hp'
    have hc := (time_partial
      (hd.comp _ ((bend_smooth hb).differentiable (by norm_num) ![r,0]))).unique he
    rw [bend_zero] at hc
    exact hc
  · have h := H.corrected_row hb hH hm μ
    rw [bend_zero, zero_mul, zero_mul, add_zero] at h
    exact h

private theorem corrected_tt (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain)
    (i : Fin 2) (μ : Fin 4) :
    partialDeriv 0 ((H.corrected hb).tangent i μ) ![r,0] =
      partialDeriv 0 (H.tangent i.castSucc μ) ![r,0,0] := by
  have hm := H.corrected_mem hb hp
  have hd := (H.corrected hb).differentiableAt_tangent hm (by norm_num)
    (H.corrected_regular hb hH) i μ
  have he : HasDerivAt (fun t : ℝ => (![t,0,0] : Z)) (Pi.single 0 1 : Z) r := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [Pi.single_apply] using hasDerivAt_id' r
    · simpa [Pi.single_apply] using hasDerivAt_const r (0 : ℝ)
    · simpa [Pi.single_apply] using hasDerivAt_const r (0 : ℝ)
  have hx := (H.differentiableAt_tangent hp (by norm_num) hH i.castSucc μ).hasFDerivAt.comp_hasDerivAt r he
  apply (time_partial hd).unique
  apply hx.congr_of_eventuallyEq
  filter_upwards [he.continuousAt (H.isOpen_domain.mem_nhds hp)] with t ht
  exact congrFun (H.corrected_vel hb hH ht i) μ

private theorem corrected_uu (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain)
    (μ : Fin 4) :
    partialDeriv 1 ((H.corrected hb).tangent 1 μ) ![r,0] =
      partialDeriv 1 (H.tangent 1 μ) ![r,0,0] + b r * H.tangent 2 μ ![r,0,0] := by
  have hm := H.corrected_mem hb hp
  have hd := (H.corrected hb).differentiableAt_tangent hm (by norm_num)
    (H.corrected_regular hb hH) 1 μ
  have hp' : bend b ![r,0] ∈ H.domain := by rwa [bend_zero]
  have hrow := bend_row b r 0
  rw [zero_mul, zero_smul, add_zero] at hrow
  have hx (j : Fin 3) := (H.differentiableAt_tangent hp' (by norm_num) hH j μ).hasFDerivAt.comp_hasDerivAt
    0 hrow
  have hs := (hx 1).add (((hasDerivAt_id' (0 : ℝ)).mul_const (b r)).mul (hx 2))
  simp only [Function.comp_apply, bend_zero, zero_mul, one_mul, add_zero] at hs
  apply (slice_partial hd).unique
  apply hs.congr_of_eventuallyEq
  filter_upwards [hrow.continuousAt (H.isOpen_domain.mem_nhds hp')] with u hu
  exact H.corrected_row hb hH hu μ

/-- Affineness of the central curve and transport of the displacement
are inherited unchanged from the strip. -/
theorem corrected_time (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain)
    (i : Fin 2) :
    (H.corrected hb).D 0 ((H.corrected hb).vel i) ![r,0] =
      H.D 0 (H.vel i.castSucc) ![r,0,0] := by
  ext μ
  change partialDeriv 0 ((H.corrected hb).tangent i μ) ![r,0] +
    (∑ α, ∑ β, H.ambient.christoffel μ α β (H.point (bend b ![r,0])) *
      (H.corrected hb).vel 0 ![r,0] α * (H.corrected hb).vel i ![r,0] β) = _
  rw [H.corrected_tt hb hH hp i μ, bend_zero, H.corrected_vel hb hH hp 0,
    H.corrected_vel hb hH hp i]
  rfl

/-- Exact acceleration change at the original ray. -/
theorem corrected_acceleration (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain) :
    (H.corrected hb).D 1 ((H.corrected hb).vel 1) ![r,0] =
      fun μ => H.D 1 (H.vel 1) ![r,0,0] μ + b r * H.vel 2 ![r,0,0] μ := by
  ext μ
  change partialDeriv 1 ((H.corrected hb).tangent 1 μ) ![r,0] +
    (∑ α, ∑ β, H.ambient.christoffel μ α β (H.point (bend b ![r,0])) *
      (H.corrected hb).vel 1 ![r,0] α * (H.corrected hb).vel 1 ![r,0] β) = _
  rw [H.corrected_uu hb hH hp μ, bend_zero, H.corrected_vel hb hH hp 1]
  rw [add_right_comm]
  rfl

/-- A screen direction, a longitudinal direction pairing to one,
and the prescribed central jets of one three-parameter strip.
The longitudinal scalar normalisation holds near the evaluation point
so that it can be differentiated. -/
structure StripProfile (r T R : ℝ) (B : ℝ → ℝ) (e : Fin 4 → ℝ) : Prop where
  mem : ![r,0,0] ∈ H.domain
  smooth : H.ambient.IsSmooth 2
  regular : H.Regular 3
  affine : H.D 0 (H.vel 0) ![r,0,0] = 0
  null : H.ambient.IsNull (H.point ![r,0,0]) (H.vel 0 ![r,0,0])
  unit : H.ambient.inner (H.point ![r,0,0]) e e = 1
  orthogonal : H.ambient.inner (H.point ![r,0,0]) e (H.vel 0 ![r,0,0]) = 0
  tidal : H.ambient.screenTidal (H.point ![r,0,0]) (H.vel 0 ![r,0,0]) e e = R
  displacement : H.vel 1 ![r,0,0] = (T - r) • e
  transport : H.D 0 (H.vel 1) ![r,0,0] = (-1 : ℝ) • e
  primitive : ∀ᶠ t in 𝓝 r, H.pair (H.D 1 (H.vel 1)) (H.vel 0) ![t,0,0] = B t
  longitudinal : ∀ᶠ t in 𝓝 r, H.pair (H.vel 2) (H.vel 0) ![t,0,0] = 1

theorem corrected_longitudinal (hH : H.Regular 3) (hp : ![r,0,0] ∈ H.domain) :
    (H.corrected hb).longitudinal r =
      H.pair (H.D 1 (H.vel 1)) (H.vel 0) ![r,0,0] +
      b r * H.pair (H.vel 2) (H.vel 0) ![r,0,0] := by
  have hpt : (H.corrected hb).point ![r,0] = H.point ![r,0,0] :=
    congrArg H.point (bend_zero _ _)
  unfold longitudinal pair
  rw [hpt, H.corrected_acceleration hb hH hp, H.corrected_vel hb hH hp 0,
    MetricField.inner_add_left, MetricField.inner_smul_left]
  rfl

variable {H} {T R : ℝ} {B : ℝ → ℝ} {e : Fin 4 → ℝ}

/-- All smooth longitudinal redistributions arise from this single
strip by the explicit quadratic substitution. -/
theorem StripProfile.realize (h : H.StripProfile r T R B e) :
    (H.corrected hb).LinearProfile r T R (fun t => B t + b t) e := by
  have hpt : (H.corrected hb).point ![r,0] = H.point ![r,0,0] :=
    congrArg H.point (bend_zero _ _)
  have ht := H.corrected_vel hb h.regular h.mem 0
  refine ⟨H.corrected_mem hb h.mem, h.smooth, H.corrected_regular hb h.regular,
    (H.corrected_time hb h.regular h.mem 0).trans h.affine,
    ?_, ?_, ?_, ?_, (H.corrected_vel hb h.regular h.mem 1).trans h.displacement,
    (H.corrected_time hb h.regular h.mem 1).trans h.transport, ?_⟩
  · rw [hpt, ht]; exact h.null
  · rw [hpt]; exact h.unit
  · rw [hpt, ht]; exact h.orthogonal
  · rw [hpt, ht]; exact h.tidal
  · have hc : Continuous (fun t : ℝ => (![t,0,0] : Z)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    filter_upwards [hc.continuousAt (x := r) (H.isOpen_domain.mem_nhds h.mem),
      h.primitive, h.longitudinal] with t hp ht' hu
    rw [H.corrected_longitudinal hb h.regular hp, ht', hu, mul_one]

end PseudoRiemannian.Penrose.Variation
