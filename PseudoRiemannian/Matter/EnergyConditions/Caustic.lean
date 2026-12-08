import Mathlib.Analysis.Calculus.Deriv.MeanValue
import PseudoRiemannian.Matter.EnergyConditions.Focusing
import PseudoRiemannian.Matter.EnergyConditions.NullFocusing

/-!
# Finite-Parameter Caustic / Riccati Blow-Up Theorem

This file formalizes the Riccati caustic lemma used in the focusing step of Hawking–Penrose-type
arguments (it is not itself a singularity theorem): the 1D Riccati comparison and
finite-parameter blow-up lemma, together with its direct applications to both timelike geodesic congruences under the Strong Energy Condition (SEC) and
null geodesic congruences under the Null Energy Condition (NEC).

## Main results

1. **General 1D Riccati comparison and finite-time blow-up** (for `d > 0`, `θ 0 < 0`,
   `deriv θ t ≤ -(θ t)² / d` on `[0, T]`):
   * `riccati_neg_of_le`: `∀ t ∈ Set.Icc 0 T, θ t < 0`.
   * `riccati_inv_deriv_ge`: `∀ t ∈ Set.Icc 0 T, 1 / d ≤ deriv (fun s => (θ s)⁻¹) t`.
   * `riccati_inv_bound`: `∀ t ∈ Set.Icc 0 T, (θ 0)⁻¹ + t / d ≤ (θ t)⁻¹`.
   * `riccati_no_extension_past_caustic`: `T < -d / θ 0`.
   * `riccati_comparison_bound`:
     `∀ t ∈ Set.Icc 0 T, 0 < 1 + (θ 0 / d) * t ∧ θ t ≤ θ 0 / (1 + (θ 0 / d) * t)`.
   * `riccati_no_global_extension`: ODE statement: no solution exists on `[0, ∞)`.

2. **Timelike SEC Geodesic Congruence Caustic Theorem**:
   * `MetricField.timelike_caustic_bound_of_sec`: for an irrotational unit timelike geodesic
     congruence `u` solving `G_{μν} = κ² T_{μν}` with SEC along an integral curve `γ` on `[0, τ]`
     and `θ₀ = θ(γ 0) < 0`, we have `τ < -m / θ₀` (in dimension `n = m + 1`, `2 ≤ m`).
   * `MetricField.timelike_caustic_bound_of_sec_4d`: 4D specialization `τ < -3 / θ₀`.

3. **Null NEC Geodesic Congruence Caustic Theorem**:
   * `MetricField.null_caustic_bound_of_nec`: for a closed-`k♭` ("twist-free") nonvanishing affinely parameterized
     null geodesic congruence `k` solving `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC along an
     integral curve `γ` on `[0, τ]` and `θ₀ = θ(γ 0) < 0`, we have `τ < -(m - 1) / θ₀`
     (in dimension `n = m + 1`, `2 ≤ m`, for any cosmological constant `Λ ∈ ℝ`).
   * `MetricField.null_caustic_bound_of_nec_4d`: 4D specialization `τ < -2 / θ₀`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### 1. General 1D Riccati comparison and finite-time blow-up -/

/-- If `θ` is differentiable on `[0, T]` with `0 ≤ T`, `θ 0 < 0`, and
`deriv θ t ≤ -(θ t)² / d` for `d > 0`, then `θ t < 0` on all of `[0, T]`. -/
theorem riccati_neg_of_le {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / d) :
    ∀ t ∈ Set.Icc 0 T, θ t < 0 := by
  have hcont : ContinuousOn θ (Set.Icc 0 T) :=
    fun t ht => (hθ_diff t ht).continuousAt.continuousWithinAt
  have hdiff_int : DifferentiableOn ℝ θ (interior (Set.Icc 0 T)) :=
    fun t ht => (hθ_diff t (interior_subset ht)).differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Icc 0 T), deriv θ t ≤ 0 := by
    intro t ht
    have hle := hriccati t (interior_subset ht)
    have hneg : -(θ t) ^ 2 / d ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hd.le)
    exact hle.trans hneg
  have hanti : AntitoneOn θ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff_int hnonpos
  intro t ht
  have hle : θ t ≤ θ 0 := hanti (Set.left_mem_Icc.mpr hT) ht ht.1
  exact lt_of_le_of_lt hle hθ₀

/-- Under the Riccati differential inequality `deriv θ t ≤ -(θ t)² / d` (`d > 0`) with `θ 0 < 0`,
the reciprocal `t ↦ (θ t)⁻¹` has derivative bounded below by `1 / d` on `[0, T]`. -/
theorem riccati_inv_deriv_ge {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / d) :
    ∀ t ∈ Set.Icc 0 T, 1 / d ≤ deriv (fun s => (θ s)⁻¹) t := by
  have hneg := riccati_neg_of_le hd hT hθ_diff hθ₀ hriccati
  intro t ht
  have hθt_ne : θ t ≠ 0 := (hneg t ht).ne
  have hinv_has : HasDerivAt (fun s => (θ s)⁻¹) (-(deriv θ t) / (θ t) ^ 2) t :=
    (hθ_diff t ht).hasDerivAt.inv hθt_ne
  rw [hinv_has.deriv]
  have hsq_pos : 0 < (θ t) ^ 2 := sq_pos_of_ne_zero hθt_ne
  have h1 : (θ t) ^ 2 / d ≤ -(deriv θ t) := by
    have := hriccati t ht
    rw [neg_div] at this
    linarith
  have h2 : ((θ t) ^ 2 / d) / (θ t) ^ 2 ≤ -(deriv θ t) / (θ t) ^ 2 :=
    div_le_div_of_nonneg_right h1 hsq_pos.le
  have hsimp : ((θ t) ^ 2 / d) / (θ t) ^ 2 = 1 / d := by
    field_simp [hsq_pos.ne', hd.ne']
  rwa [hsimp] at h2

/-- Integral (MVT) form of the Riccati inequality:
`(θ 0)⁻¹ + t / d ≤ (θ t)⁻¹` for every `t ∈ [0, T]`. -/
theorem riccati_inv_bound {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / d) :
    ∀ t ∈ Set.Icc 0 T, (θ 0)⁻¹ + t / d ≤ (θ t)⁻¹ := by
  have hneg := riccati_neg_of_le hd hT hθ_diff hθ₀ hriccati
  have hinv_ge := riccati_inv_deriv_ge hd hT hθ_diff hθ₀ hriccati
  let φ : ℝ → ℝ := fun s => (θ s)⁻¹ - s / d
  have hφ_has : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt φ (deriv (fun r => (θ r)⁻¹) s - 1 / d) s := by
    intro s hs
    have hθs_ne : θ s ≠ 0 := (hneg s hs).ne
    have hinv_diff : DifferentiableAt ℝ (fun r => (θ r)⁻¹) s :=
      ((hθ_diff s hs).hasDerivAt.inv hθs_ne).differentiableAt
    have hlin : HasDerivAt (fun r => r / d) (1 / d) s :=
      (hasDerivAt_id s).div_const d
    exact hinv_diff.hasDerivAt.sub hlin
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    fun s hs => (hφ_has s hs).differentiableAt.continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc 0 T)) :=
    fun s hs => (hφ_has s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hφ_nonneg : ∀ s ∈ interior (Set.Icc 0 T), 0 ≤ deriv φ s := by
    intro s hs
    rw [(hφ_has s (interior_subset hs)).deriv]
    linarith [hinv_ge s (interior_subset hs)]
  have hmono : MonotoneOn φ (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hφ_cont hφ_diff hφ_nonneg
  intro t ht
  have hle : φ 0 ≤ φ t := hmono (Set.left_mem_Icc.mpr hT) ht ht.1
  dsimp [φ] at hle
  rw [zero_div, sub_zero] at hle
  linarith

/-- **Finite-parameter caustic bound**: a differentiable solution of `deriv θ t ≤ -(θ t)² / d`
(`d > 0`) on `[0, T]` with `θ 0 < 0` cannot extend to or past the caustic time `-d / θ 0`:
necessarily `T < -d / θ 0`. -/
theorem riccati_no_extension_past_caustic {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / d) :
    T < -d / θ 0 := by
  have hT_mem : T ∈ Set.Icc 0 T := Set.right_mem_Icc.mpr hT
  have hθT_neg : θ T < 0 := riccati_neg_of_le hd hT hθ_diff hθ₀ hriccati T hT_mem
  have hinv_T : (θ 0)⁻¹ + T / d ≤ (θ T)⁻¹ :=
    riccati_inv_bound hd hT hθ_diff hθ₀ hriccati T hT_mem
  have hinv_T_neg : (θ T)⁻¹ < 0 := inv_lt_zero.mpr hθT_neg
  have hlt : T / d < -(θ 0)⁻¹ := by linarith
  have hmul : d * (T / d) < d * (-(θ 0)⁻¹) := mul_lt_mul_of_pos_left hlt hd
  have hlhs : d * (T / d) = T := mul_div_cancel₀ T hd.ne'
  have hrhs : d * (-(θ 0)⁻¹) = -d / θ 0 := by
    rw [mul_neg, neg_div, div_eq_mul_inv]
  rwa [hlhs, hrhs] at hmul

/-- **Riccati comparison bound**: on `[0, T]`, the denominator `1 + (θ 0 / d) * t` remains
strictly positive and `θ t ≤ θ 0 / (1 + (θ 0 / d) * t)`. -/
theorem riccati_comparison_bound {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / d) :
    ∀ t ∈ Set.Icc 0 T,
      0 < 1 + (θ 0 / d) * t ∧ θ t ≤ θ 0 / (1 + (θ 0 / d) * t) := by
  have hneg := riccati_neg_of_le hd hT hθ_diff hθ₀ hriccati
  have hinv := riccati_inv_bound hd hT hθ_diff hθ₀ hriccati
  have hT_lt := riccati_no_extension_past_caustic hd hT hθ_diff hθ₀ hriccati
  intro t ht
  have ht_lt : t < -d / θ 0 := lt_of_le_of_lt ht.2 hT_lt
  have hcoef_neg : θ 0 / d < 0 := div_neg_of_neg_of_pos hθ₀ hd
  have hdenom_pos : 0 < 1 + (θ 0 / d) * t := by
    have hmul : (θ 0 / d) * (-d / θ 0) < (θ 0 / d) * t :=
      mul_lt_mul_of_neg_left ht_lt hcoef_neg
    have hsimp : (θ 0 / d) * (-d / θ 0) = -1 := by
      field_simp [hd.ne', hθ₀.ne]
    linarith
  refine ⟨hdenom_pos, ?_⟩
  have hθt_neg : θ t < 0 := hneg t ht
  have hprod_pos : 0 < θ 0 * θ t := mul_pos_of_neg_of_neg hθ₀ hθt_neg
  have hinv_t : (θ 0)⁻¹ + t / d ≤ (θ t)⁻¹ := hinv t ht
  have hmul : ((θ 0)⁻¹ + t / d) * (θ 0 * θ t) ≤ (θ t)⁻¹ * (θ 0 * θ t) :=
    mul_le_mul_of_nonneg_right hinv_t hprod_pos.le
  have hlhs : ((θ 0)⁻¹ + t / d) * (θ 0 * θ t) = (1 + (θ 0 / d) * t) * θ t := by
    field_simp [hθ₀.ne, hd.ne']
  have hrhs : (θ t)⁻¹ * (θ 0 * θ t) = θ 0 := by
    field_simp [hθt_neg.ne]
  rw [hlhs, hrhs] at hmul
  exact (le_div_iff₀ hdenom_pos).mpr (by linarith)

/-- **No global forward extension**: no function differentiable on `[0, ∞)` can satisfy
`deriv θ t ≤ -(θ t)² / d` (`d > 0`) for all `t ≥ 0` with `θ 0 < 0`. -/
theorem riccati_no_global_extension {d : ℝ} (hd : 0 < d) {θ : ℝ → ℝ}
    (hθ_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ θ t)
    (hθ₀ : θ 0 < 0)
    (hriccati : ∀ t : ℝ, 0 ≤ t → deriv θ t ≤ -(θ t) ^ 2 / d) :
    False := by
  let T : ℝ := -d / θ 0
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    rw [neg_div]
    exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hd.le hθ₀.le)
  have hlt : T < -d / θ 0 :=
    riccati_no_extension_past_caustic hd hT_nonneg
      (fun t ht => hθ_diff t ht.1) hθ₀ (fun t ht => hriccati t ht.1)
  exact lt_irrefl T hlt

/-! ### 2. Chain rule helper along an integral curve -/

/-- Chain rule along an integral curve `γ : ℝ → Fin n → ℝ`: if `f` is differentiable at `γ t`
and `HasDerivAt γ v t`, then `s ↦ f (γ s)` has derivative `∑ μ, v μ * partialDeriv μ f (γ t)`
at `t`. -/
private lemma hasDerivAt_comp_integral_curve {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {γ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t))
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ μ : Fin n, v μ * partialDeriv μ f (γ t)) t := by
  have hcomp : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  have hv : v = ∑ μ : Fin n, v μ • Pi.single μ (1 : ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  convert hcomp using 1
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

namespace MetricField

/-- On a `C^2` metric `g`, the congruence expansion `θ = ∇_μ u^μ` of a `C^2` vector field `u`
is differentiable at every point `x ∈ g.domain`. -/
private lemma differentiableAt_congruenceExpansion {n : ℕ} (g : MetricField n)
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain) :
    DifferentiableAt ℝ (g.congruenceExpansion u) x := by
  have hdu : ∀ α : Fin n, DifferentiableAt ℝ (fun y => u y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hu α)
  unfold congruenceExpansion
  refine DifferentiableAt.fun_sum fun μ _ => ?_
  unfold velGrad covDerivVector
  exact (differentiableAt_partialDeriv μ g.isOpen_domain hx le_rfl (hu μ)).fun_add
    (DifferentiableAt.fun_sum fun σ _ =>
      (g.differentiableAt_christoffel hx hg μ μ σ).fun_mul (hdu σ))

/-- On a `C^2` metric `g`, the null expansion `θ = ∇_μ k^μ` of a `C^2` vector field `k`
is differentiable at every point `x ∈ g.domain`. -/
private lemma differentiableAt_nullExpansion {n : ℕ} (g : MetricField n)
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {k : (Fin n → ℝ) → (Fin n → ℝ)}
    (hk : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => k y α) g.domain) :
    DifferentiableAt ℝ (g.nullExpansion k) x := by
  have hdk : ∀ α : Fin n, DifferentiableAt ℝ (fun y => k y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hk α)
  unfold nullExpansion
  refine DifferentiableAt.fun_sum fun μ _ => ?_
  unfold covDerivVector
  exact (differentiableAt_partialDeriv μ g.isOpen_domain hx le_rfl (hk μ)).fun_add
    (DifferentiableAt.fun_sum fun σ _ =>
      (g.differentiableAt_christoffel hx hg μ μ σ).fun_mul (hdk σ))

/-! ### 3. Timelike SEC Geodesic Congruence Caustic Theorem -/

/-- **Timelike SEC Geodesic Congruence Caustic Theorem** (dimension `n = m + 1 ≥ 3`, `2 ≤ m`):
On a `C^2` Lorentzian spacetime with an `OrthonormalCoframe m g (-1)`, let `u` be a `C^2`
geodesic unit timelike congruence on `g.domain` and `γ` an integral curve of `u` defined on
`[0, τ]` (`0 ≤ τ`) along which `u` is irrotational (`ω = 0`) and `G_{μν} = κ² T_{μν}` holds
with the Strong Energy Condition. If the initial expansion is negative,
`θ₀ := g.congruenceExpansion u (γ 0) < 0`, then the congruence cannot remain regular past the
caustic proper time: `τ < -(m : ℝ) / θ₀`. -/
theorem timelike_caustic_bound_of_sec {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin (m + 1), g.congruenceAccel u α y = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → Fin (m + 1) → ℝ}
    (hγ : ∀ t ∈ Set.Icc 0 τ, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t)
    (hirrot : ∀ t ∈ Set.Icc 0 τ,
      ∀ α β : Fin (m + 1), g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 τ,
      ∀ μ ν : Fin (m + 1), g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t ∈ Set.Icc 0 τ, g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    τ < -(m : ℝ) / g.congruenceExpansion u (γ 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let θ : ℝ → ℝ := fun t => g.congruenceExpansion u (γ t)
  have hθ_has : ∀ t ∈ Set.Icc 0 τ,
      HasDerivAt θ
        (∑ μ : Fin (m + 1), u (γ t) μ * partialDeriv μ (g.congruenceExpansion u) (γ t)) t :=
    fun t ht =>
      hasDerivAt_comp_integral_curve
        (g.differentiableAt_congruenceExpansion (hγ t ht).1 hg hu)
        (hγ t ht).2
  have hriccati : ∀ t ∈ Set.Icc 0 τ, deriv θ t ≤ -(θ t) ^ 2 / (m : ℝ) := by
    intro t ht
    rw [(hθ_has t ht).deriv]
    have hfocus := g.raychaudhuri_focusing_of_sec_orthonormal hm e (hγ t ht).1 hg hu hu_unit
      hgeod (hirrot t ht) (hE t ht) (hsec t ht)
    have hdim : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    rwa [hdim] at hfocus
  exact riccati_no_extension_past_caustic hm_pos hτ
    (fun t ht => (hθ_has t ht).differentiableAt) hθ₀ hriccati

/-- **Four-dimensional Timelike SEC Geodesic Congruence Caustic Theorem** (`m = 3`, `n = 4`):
under `G_{μν} = κ² T_{μν}` with SEC along an integral curve `γ` on `[0, τ]` of an irrotational
geodesic unit timelike congruence `u` with `θ₀ = θ(γ 0) < 0`, we have `τ < -3 / θ₀`. -/
theorem timelike_caustic_bound_of_sec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin 4, g.congruenceAccel u α y = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t ∈ Set.Icc 0 τ, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t)
    (hirrot : ∀ t ∈ Set.Icc 0 τ,
      ∀ α β : Fin 4, g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 τ,
      ∀ μ ν : Fin 4, g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t ∈ Set.Icc 0 τ, g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    τ < -3 / g.congruenceExpansion u (γ 0) := by
  have h := g.timelike_caustic_bound_of_sec (m := 3) (by decide) e hg hu hu_unit hgeod
    hτ hγ hirrot hE hsec hθ₀
  norm_num at h
  exact h

/-! ### 4. Null NEC Geodesic Congruence Caustic Theorem -/

/-- **Null NEC Geodesic Congruence Caustic Theorem** (dimension `n = m + 1 ≥ 3`, `2 ≤ m`, with
arbitrary cosmological constant `Λ ∈ ℝ`):
On a `C^2` Lorentzian spacetime with an `OrthonormalCoframe m g (-1)`, let `k` be a `C^2`
affinely parameterized null geodesic congruence on `g.domain` and `γ` an integral curve of `k`
defined on `[0, τ]` (`0 ≤ τ`) along which `k` is nonvanishing and twist-free (`B_{αβ} = B_{βα}`),
and `G_{μν} + Λ g_{μν} = κ² T_{μν}` holds with the Null Energy Condition. If the initial optical
expansion is negative, `θ₀ := g.nullExpansion k (γ 0) < 0`, then the congruence cannot remain
regular past the caustic affine parameter: `τ < -((m : ℝ) - 1) / θ₀`. -/
theorem null_caustic_bound_of_nec {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    (hg : g.IsSmooth 2)
    {k : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hk : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hgeod : ∀ y ∈ g.domain, ∀ μ : Fin (m + 1),
      ∑ ν : Fin (m + 1), k y ν * g.covDerivVector k ν μ y = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → Fin (m + 1) → ℝ}
    (hγ : ∀ t ∈ Set.Icc 0 τ, γ t ∈ g.domain ∧ HasDerivAt γ (k (γ t)) t)
    (hk_ne : ∀ t ∈ Set.Icc 0 τ, k (γ t) ≠ 0)
    (hsymm : ∀ t ∈ Set.Icc 0 τ, ∀ α β : Fin (m + 1),
      ∑ ρ : Fin (m + 1), g.val (γ t) α ρ * g.covDerivVector k β ρ (γ t) =
        ∑ ρ : Fin (m + 1), g.val (γ t) β ρ * g.covDerivVector k α ρ (γ t))
    {Λ κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 τ,
      ∀ μ ν : Fin (m + 1),
        g.einstein μ ν (γ t) + Λ * g.val (γ t) μ ν = κ ^ 2 * T μ ν (γ t))
    (hnec : ∀ t ∈ Set.Icc 0 τ, g.SatisfiesNEC T (γ t))
    (hθ₀ : g.nullExpansion k (γ 0) < 0) :
    τ < -((m : ℝ) - 1) / g.nullExpansion k (γ 0) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let θ : ℝ → ℝ := fun t => g.nullExpansion k (γ t)
  have hθ_has : ∀ t ∈ Set.Icc 0 τ,
      HasDerivAt θ
        (∑ μ : Fin (m + 1), k (γ t) μ * partialDeriv μ (g.nullExpansion k) (γ t)) t :=
    fun t ht =>
      hasDerivAt_comp_integral_curve
        (g.differentiableAt_nullExpansion (hγ t ht).1 hg hk)
        (hγ t ht).2
  have hriccati : ∀ t ∈ Set.Icc 0 τ, deriv θ t ≤ -(θ t) ^ 2 / ((m : ℝ) - 1) := by
    intro t ht
    rw [(hθ_has t ht).deriv]
    exact g.null_raychaudhuri_focusing_of_nec hm e (hγ t ht).1 hg hk hk_null
      (hk_ne t ht) hgeod (hsymm t ht) (hE t ht) (hnec t ht)
  exact riccati_no_extension_past_caustic hm1_pos hτ
    (fun t ht => (hθ_has t ht).differentiableAt) hθ₀ hriccati

/-- **Four-dimensional Null NEC Geodesic Congruence Caustic Theorem** (`m = 3`, `n = 4`):
under `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC along an integral curve `γ` on `[0, τ]` of a
twist-free nonvanishing affinely parameterized null geodesic congruence `k` with
`θ₀ = θ(γ 0) < 0`, we have `τ < -2 / θ₀`. -/
theorem null_caustic_bound_of_nec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {k : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hk : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hgeod : ∀ y ∈ g.domain, ∀ μ : Fin 4,
      ∑ ν : Fin 4, k y ν * g.covDerivVector k ν μ y = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t ∈ Set.Icc 0 τ, γ t ∈ g.domain ∧ HasDerivAt γ (k (γ t)) t)
    (hk_ne : ∀ t ∈ Set.Icc 0 τ, k (γ t) ≠ 0)
    (hsymm : ∀ t ∈ Set.Icc 0 τ, ∀ α β : Fin 4,
      ∑ ρ : Fin 4, g.val (γ t) α ρ * g.covDerivVector k β ρ (γ t) =
        ∑ ρ : Fin 4, g.val (γ t) β ρ * g.covDerivVector k α ρ (γ t))
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t ∈ Set.Icc 0 τ,
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γ t) + Λ * g.val (γ t) μ ν = κ ^ 2 * T μ ν (γ t))
    (hnec : ∀ t ∈ Set.Icc 0 τ, g.SatisfiesNEC T (γ t))
    (hθ₀ : g.nullExpansion k (γ 0) < 0) :
    τ < -2 / g.nullExpansion k (γ 0) := by
  have h := g.null_caustic_bound_of_nec (m := 3) (by decide) e hg hk hk_null hgeod
    hτ hγ hk_ne hsymm hE hnec hθ₀
  norm_num at h
  exact h

end MetricField

end PseudoRiemannian
