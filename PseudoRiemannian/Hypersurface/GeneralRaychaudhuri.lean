import PseudoRiemannian.Hypersurface.CongruenceKinematics
import PseudoRiemannian.Hypersurface.Raychaudhuri
import PseudoRiemannian.Integral.VolumeDivergence

/-!
# General Raychaudhuri equation for arbitrary unit timelike congruences

Building on `PseudoRiemannian.Hypersurface.CongruenceKinematics`, this file proves the general
Raychaudhuri equation for an arbitrary `C^2` unit timelike congruence `u` (`g_{μν} u^μ u^ν = -1`)
on any `C^2` pseudo-Riemannian `MetricField n` (`n ≥ 2`), including non-zero acceleration `a^α`,
shear `σ_{αβ}`, and vorticity `ω_{αβ}`:

1. **Ricci identity** (`covDerivTensor11`, `ricci_identity_vector`):
   `(∇_μ ∇_ν - ∇_ν ∇_μ) u^α = ∑ σ, R^α_{σμν} u^σ`.
2. **General Raychaudhuri equation** (`general_raychaudhuri`):
   `u^μ ∂_μ θ = -θ² / (n - 1) - σ² + ω² - R_{μν} u^μ u^ν + ∇_μ a^μ`.
3. **Divergence form** (`general_raychaudhuri_divergence`):
   `R_{μν} u^μ u^ν = ∇_μ (a^μ - θ u^μ) + ((n - 2) / (n - 1)) θ² - σ² + ω²`.
4. **Coordinate-box integrated form** (`general_raychaudhuri_box`) via
   `MetricField.integral_volDensity_divVector_box`.
5. **Recovery of Gaussian-normal Raychaudhuri** (`gaussianNormal_raychaudhuri_from_general`)
   for `gn : GaussianNormalMetric m (-1)` and `u = ∂_0`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 1. Ricci identity and General Raychaudhuri equation -/

/-- Covariant derivative of a `(1, 1)` tensor field `T^α_β`:
`∇_λ T^α_β = ∂_λ T^α_β + ∑ τ, Γ^α_{λτ} T^τ_β - ∑ τ, Γ^τ_{λβ} T^α_τ`. -/
noncomputable def covDerivTensor11 (T : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (lam α β : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y α β) x +
    ∑ τ : Fin n, g.christoffel α lam τ x * T x τ β -
    ∑ τ : Fin n, g.christoffel τ lam β x * T x α τ

/-- **Ricci identity** for a `C^2` vector field `u` on a `C^2` metric `g`:
`(∇_μ ∇_ν - ∇_ν ∇_μ) u^α = ∑ σ, R^α_{σμν} u^σ`. -/
theorem ricci_identity_vector {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (α μ ν : Fin n) :
    g.covDerivTensor11 (fun y a b => g.covDerivVector u b a y) μ α ν x -
      g.covDerivTensor11 (fun y a b => g.covDerivVector u b a y) ν α μ x =
    ∑ σ : Fin n, g.riemann α σ μ ν x * u x σ := by
  have hdu : ∀ σ : Fin n, DifferentiableAt ℝ (fun y => u y σ) x :=
    fun σ => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hu σ)
  have hddu : ∀ p q σ : Fin n, DifferentiableAt ℝ (partialDeriv q (fun y => u y σ)) x :=
    fun _ q σ => differentiableAt_partialDeriv q g.isOpen_domain hx le_rfl (hu σ)
  have hdΓ : ∀ a b c : Fin n, DifferentiableAt ℝ (g.christoffel a b c) x :=
    fun a b c => g.differentiableAt_christoffel hx hg a b c
  have hpd_cov : ∀ p q : Fin n,
      partialDeriv p (fun y => g.covDerivVector u q α y) x =
        partialDeriv p (partialDeriv q (fun y => u y α)) x +
        (∑ σ : Fin n, partialDeriv p (g.christoffel α q σ) x * u x σ) +
        (∑ σ : Fin n, g.christoffel α q σ x * partialDeriv p (fun y => u y σ) x) := by
    intro p q
    unfold covDerivVector
    rw [partialDeriv_add p (hddu p q α)
          (DifferentiableAt.fun_sum fun σ _ => (hdΓ α q σ).fun_mul (hdu σ)),
        partialDeriv_sum Finset.univ p (fun σ _ => (hdΓ α q σ).fun_mul (hdu σ))]
    have hmul : ∀ σ : Fin n,
        partialDeriv p (fun y => g.christoffel α q σ y * u y σ) x =
          partialDeriv p (g.christoffel α q σ) x * u x σ +
          g.christoffel α q σ x * partialDeriv p (fun y => u y σ) x :=
      fun σ => partialDeriv_mul p (hdΓ α q σ) (hdu σ)
    simp_rw [hmul, Finset.sum_add_distrib]
    ring
  have hΓ_cov : ∀ p q : Fin n,
      ∑ τ : Fin n, g.christoffel α p τ x * g.covDerivVector u q τ x =
        (∑ τ : Fin n, g.christoffel α p τ x * partialDeriv q (fun y => u y τ) x) +
        (∑ σ : Fin n, (∑ τ : Fin n, g.christoffel α p τ x * g.christoffel τ q σ x) * u x σ) := by
    intro p q
    unfold covDerivVector
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by ring
  unfold covDerivTensor11
  rw [hpd_cov μ ν, hpd_cov ν μ, hΓ_cov μ ν, hΓ_cov ν μ]
  have hcomm : partialDeriv μ (partialDeriv ν (fun y => u y α)) x =
      partialDeriv ν (partialDeriv μ (fun y => u y α)) x :=
    partialDeriv_comm μ ν g.isOpen_domain hx (hu α)
  have hsym_Γ :
      ∑ τ : Fin n, g.christoffel τ μ ν x * g.covDerivVector u τ α x =
      ∑ τ : Fin n, g.christoffel τ ν μ x * g.covDerivVector u τ α x :=
    Finset.sum_congr rfl fun τ _ => by rw [g.christoffel_symm hx τ μ ν]
  rw [hcomm, hsym_Γ]
  unfold riemann
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **General Raychaudhuri equation** for a `C^2` unit timelike congruence `u` on a `C^2` metric
`g` in dimension `n ≥ 2`:
`∑ μ, u^μ ∂_μ θ = -θ² / (n - 1) - σ² + ω² - ∑ μ ν, R_{μν} u^μ u^ν + ∑ μ, ∇_μ a^μ`. -/
theorem general_raychaudhuri (hn : 2 ≤ n) {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ μ : Fin n, u x μ * partialDeriv μ (g.congruenceExpansion u) x =
      -(g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) -
        g.congruenceShearSq u x + g.congruenceVorticitySq u x -
        (∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * u x μ * u x ν) +
        ∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hu1 : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain :=
    fun α => (hu α).of_le (by norm_num)
  have hdu : ∀ α : Fin n, DifferentiableAt ℝ (fun y => u y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hu α)
  have hdB : ∀ α β : Fin n, DifferentiableAt ℝ (g.velGrad u α β) x := by
    intro α β
    unfold velGrad covDerivVector
    exact (differentiableAt_partialDeriv β g.isOpen_domain hx le_rfl (hu α)).fun_add
      (DifferentiableAt.fun_sum fun σ _ =>
        (g.differentiableAt_christoffel hx hg α β σ).fun_mul (hdu σ))
  -- Step 1: Contract the Ricci identity `α = μ` and weight by `u^ν`
  have hricci_sum :
      ∑ μ : Fin n, ∑ ν : Fin n,
          u x ν * (g.covDerivTensor11 (fun y a b => g.velGrad u a b y) μ μ ν x -
            g.covDerivTensor11 (fun y a b => g.velGrad u a b y) ν μ μ x) =
        ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * u x μ * u x ν := by
    have hpt : ∀ μ ν : Fin n,
        g.covDerivTensor11 (fun y a b => g.velGrad u a b y) μ μ ν x -
          g.covDerivTensor11 (fun y a b => g.velGrad u a b y) ν μ μ x =
        ∑ σ : Fin n, g.riemann μ σ μ ν x * u x σ :=
      fun μ ν => g.ricci_identity_vector hx hg hu μ μ ν
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ν
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold ricci
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => by ring
  -- Step 2: Evaluate the second term `∑ μ ν, u^ν ∇_ν B^μ_μ = ∑ ν, u^ν ∂_ν θ`
  have hterm2 :
      ∑ μ : Fin n, ∑ ν : Fin n,
          u x ν * g.covDerivTensor11 (fun y a b => g.velGrad u a b y) ν μ μ x =
        ∑ ν : Fin n, u x ν * partialDeriv ν (g.congruenceExpansion u) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold covDerivTensor11 congruenceExpansion
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [partialDeriv_sum Finset.univ ν (fun μ _ => hdB μ μ)]
    have hcancel :
        ∑ μ : Fin n, ∑ τ : Fin n, g.christoffel μ ν τ x * g.velGrad u τ μ x =
        ∑ μ : Fin n, ∑ τ : Fin n, g.christoffel τ ν μ x * g.velGrad u μ τ x :=
      Finset.sum_comm
    linarith
  -- Step 3: Evaluate the first term via `div a = B^ν_μ B^μ_ν + u^ν ∇_μ B^μ_ν`
  have hterm1 :
      ∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x =
        (∑ μ : Fin n, ∑ ν : Fin n, g.velGrad u ν μ x * g.velGrad u μ ν x) +
        ∑ μ : Fin n, ∑ ν : Fin n,
          u x ν * g.covDerivTensor11 (fun y a b => g.velGrad u a b y) μ μ ν x := by
    have hpt : ∀ μ : Fin n,
        g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x =
          (∑ ν : Fin n, g.velGrad u ν μ x * g.velGrad u μ ν x) +
          ∑ ν : Fin n, u x ν * g.covDerivTensor11 (fun y a b => g.velGrad u a b y) μ μ ν x := by
      intro μ
      unfold covDerivVector congruenceAccel covDerivTensor11
      rw [partialDeriv_sum Finset.univ μ (fun ν _ => (hdu ν).fun_mul (hdB μ ν))]
      have hmul : ∀ ν : Fin n,
          partialDeriv μ (fun y => u y ν * g.velGrad u μ ν y) x =
            partialDeriv μ (fun y => u y ν) x * g.velGrad u μ ν x +
            u x ν * partialDeriv μ (g.velGrad u μ ν) x :=
        fun ν => partialDeriv_mul μ (hdu ν) (hdB μ ν)
      simp_rw [hmul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hB :
          ∑ ν : Fin n, g.velGrad u ν μ x * g.velGrad u μ ν x =
            (∑ ν : Fin n, partialDeriv μ (fun y => u y ν) x * g.velGrad u μ ν x) +
            ∑ ν : Fin n, (∑ σ : Fin n, g.christoffel ν μ σ x * u x σ) * g.velGrad u μ ν x := by
        unfold velGrad covDerivVector
        simp_rw [add_mul, Finset.sum_add_distrib]
      have hΓ1 :
          ∑ σ : Fin n, g.christoffel μ μ σ x * ∑ ν : Fin n, u x ν * g.velGrad u σ ν x =
          ∑ ν : Fin n, u x ν * ∑ τ : Fin n, g.christoffel μ μ τ x * g.velGrad u τ ν x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
      have hΓ2 :
          ∑ ν : Fin n, (∑ σ : Fin n, g.christoffel ν μ σ x * u x σ) * g.velGrad u μ ν x =
          ∑ ν : Fin n, u x ν * ∑ τ : Fin n, g.christoffel τ μ ν x * g.velGrad u μ τ x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [hB, hΓ1, hΓ2]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
  -- Step 4: Combine with `velGrad_sq_eq_decomposition`
  have hdecomp := g.velGrad_sq_eq_decomposition hn hx hg1 hu1 hu_unit
  have hB_comm :
      ∑ μ : Fin n, ∑ ν : Fin n, g.velGrad u ν μ x * g.velGrad u μ ν x =
      ∑ α : Fin n, ∑ β : Fin n, g.velGrad u α β x * g.velGrad u β α x :=
    Finset.sum_comm
  rw [hB_comm] at hterm1
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hricci_sum
  rw [neg_div]
  linarith

/-! ### 2. Divergence form of Raychaudhuri -/

/-- **Divergence form of the general Raychaudhuri equation** (dimension `n ≥ 2`):
`R_{μν} u^μ u^ν = ∇_μ (a^μ - θ u^μ) + ((n - 2) / (n - 1)) θ² - σ² + ω²`. -/
theorem general_raychaudhuri_divergence (hn : 2 ≤ n) {u : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * u x μ * u x ν =
      (∑ μ : Fin n, g.covDerivVector
        (fun y a => g.congruenceAccel u a y - g.congruenceExpansion u y * u y a) μ μ x) +
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (g.congruenceExpansion u x) ^ 2 -
      g.congruenceShearSq u x + g.congruenceVorticitySq u x := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdu : ∀ α : Fin n, DifferentiableAt ℝ (fun y => u y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hu α)
  have hdB : ∀ α β : Fin n, DifferentiableAt ℝ (g.velGrad u α β) x := by
    intro α β
    unfold velGrad covDerivVector
    exact (differentiableAt_partialDeriv β g.isOpen_domain hx le_rfl (hu α)).fun_add
      (DifferentiableAt.fun_sum fun σ _ =>
        (g.differentiableAt_christoffel hx hg α β σ).fun_mul (hdu σ))
  have hdθ : DifferentiableAt ℝ (g.congruenceExpansion u) x :=
    DifferentiableAt.fun_sum fun μ _ => hdB μ μ
  have hda : ∀ α : Fin n, DifferentiableAt ℝ (g.congruenceAccel u α) x :=
    fun α => DifferentiableAt.fun_sum fun β _ => (hdu β).fun_mul (hdB α β)
  have hdiv_split :
      ∑ μ : Fin n, g.covDerivVector
          (fun y a => g.congruenceAccel u a y - g.congruenceExpansion u y * u y a) μ μ x =
        (∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x) -
        (∑ μ : Fin n, u x μ * partialDeriv μ (g.congruenceExpansion u) x) -
        (g.congruenceExpansion u x) ^ 2 := by
    have hpt : ∀ μ : Fin n,
        g.covDerivVector
            (fun y a => g.congruenceAccel u a y - g.congruenceExpansion u y * u y a) μ μ x =
          g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x -
          u x μ * partialDeriv μ (g.congruenceExpansion u) x -
          g.congruenceExpansion u x * g.velGrad u μ μ x := by
      intro μ
      unfold velGrad covDerivVector
      rw [partialDeriv_sub μ (hda μ) (hdθ.fun_mul (hdu μ)),
          partialDeriv_mul μ hdθ (hdu μ)]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hΓ :
          ∑ σ : Fin n, g.christoffel μ μ σ x * (g.congruenceExpansion u x * u x σ) =
          g.congruenceExpansion u x * ∑ σ : Fin n, g.christoffel μ μ σ x * u x σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hΓ]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ - _ - g.congruenceExpansion u x * g.congruenceExpansion u x = _
    ring
  have hray := g.general_raychaudhuri hn hx hg hu hu_unit
  rw [neg_div] at hray
  have hcoeff :
      (g.congruenceExpansion u x) ^ 2 - (g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) =
        (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (g.congruenceExpansion u x) ^ 2 := by
    field_simp [hn1]
    ring
  linarith

/-! ### 3. Coordinate-box integrated Raychaudhuri identity -/

/-- **Box-integrated general Raychaudhuri identity**: on any coordinate box `Set.Icc a b ⊆ g.domain`
(`a ≤ b`) in dimension `n + 1 ≥ 2` (`1 ≤ n`), for a `C^2` metric `g` and `C^2` unit timelike
congruence `u`, the volume integral of
`√|det g| (R_{μν} u^μ u^ν - ((n - 1) / n) θ² + σ² - ω²)`
equals the signed boundary flux of `√|det g| (a^i - θ u^i)`. -/
theorem general_raychaudhuri_box {n : ℕ} (g : MetricField (n + 1)) (hn : 1 ≤ n)
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ g.domain)
    (hg : g.IsSmooth 2)
    {u : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hu : ∀ α : Fin (n + 1), ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    (∫ x in Set.Icc a b, g.volDensity x *
      ((∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1), g.ricci μ ν x * u x μ * u x ν) -
        ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 1)) *
          (g.congruenceExpansion u x) ^ 2 +
        g.congruenceShearSq u x - g.congruenceVorticitySq u x)) =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (b i) y) *
              (g.congruenceAccel u i (i.insertNth (b i) y) -
                g.congruenceExpansion u (i.insertNth (b i) y) *
                  u (i.insertNth (b i) y) i)) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (a i) y) *
              (g.congruenceAccel u i (i.insertNth (a i) y) -
                g.congruenceExpansion u (i.insertNth (a i) y) *
                  u (i.insertNth (a i) y) i))) := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have hu1 : ∀ α : Fin (n + 1), ContDiffOn ℝ 1 (fun y => u y α) g.domain :=
    fun α => (hu α).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hB_c1 : ∀ α β : Fin (n + 1), ContDiffOn ℝ 1 (g.velGrad u α β) g.domain := by
    intro α β
    unfold velGrad covDerivVector
    exact (contDiffOn_partialDeriv β g.isOpen_domain (h11.symm ▸ hu α)).add
      (ContDiffOn.sum fun σ _ =>
        (g.contDiffOn_christoffel (k := 1) (h11.symm ▸ hg) α β σ).mul (hu1 σ))
  have hθ_c1 : ContDiffOn ℝ 1 (g.congruenceExpansion u) g.domain :=
    ContDiffOn.sum fun μ _ => hB_c1 μ μ
  have ha_c1 : ∀ α : Fin (n + 1), ContDiffOn ℝ 1 (g.congruenceAccel u α) g.domain :=
    fun α => ContDiffOn.sum fun β _ => (hu1 β).mul (hB_c1 α β)
  let V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun y α => g.congruenceAccel u α y - g.congruenceExpansion u y * u y α
  have hV_c1 : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V y μ) g.domain :=
    fun μ => (ha_c1 μ).sub (hθ_c1.mul (hu1 μ))
  have hcongr :
      (∫ x in Set.Icc a b, g.volDensity x *
        ((∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1), g.ricci μ ν x * u x μ * u x ν) -
          ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 1)) *
            (g.congruenceExpansion u x) ^ 2 +
          g.congruenceShearSq u x - g.congruenceVorticitySq u x)) =
      (∫ x in Set.Icc a b, g.volDensity x * (∑ μ : Fin (n + 1), g.covDerivVector V μ μ x)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    congr 1
    have hdiv := g.general_raychaudhuri_divergence (by omega : 2 ≤ n + 1) (hbox hx) hg hu hu_unit
    linarith
  rw [hcongr]
  exact g.integral_volDensity_divVector_box hle hbox hg1 hV_c1

end MetricField

/-! ### 4. Recovery of Gaussian-normal Raychaudhuri equation -/

namespace GaussianNormalMetric

variable {m : ℕ} (gn : GaussianNormalMetric m (-1))

/-- The normal coordinate vector field `u = ∂_0` on a Lorentzian Gaussian normal spacetime. -/
def normalUnit (_ : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases 1 (fun _ => 0)

/-- `normalUnit` is unit timelike everywhere on a Lorentzian `GaussianNormalMetric m (-1)`. -/
theorem normalUnit_isUnitTimelike (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.IsUnitTimelike normalUnit x := by
  unfold MetricField.IsUnitTimelike normalUnit
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp [toMetricField_val_00]

/-- Lowered `0`-component of `normalUnit`: `u_0 = -1`. -/
theorem lowerVec_normalUnit_zero (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.lowerVec normalUnit 0 x = -1 := by
  unfold MetricField.lowerVec normalUnit
  rw [Fin.sum_univ_succ]
  simp [toMetricField_val_00]

/-- Lowered spatial components of `normalUnit`: `u_{i+1} = 0`. -/
theorem lowerVec_normalUnit_succ (i : Fin m) (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.lowerVec normalUnit i.succ x = 0 := by
  unfold MetricField.lowerVec normalUnit
  rw [Fin.sum_univ_succ]
  simp [toMetricField_val_i0]

/-- Velocity gradient of `∂_0` in Gaussian normal coordinates: `B^0_0 = 0`. -/
theorem velGrad_normalUnit_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.velGrad normalUnit 0 0 x = 0 := by
  unfold MetricField.velGrad MetricField.covDerivVector normalUnit
  rw [Fin.sum_univ_succ]
  simp [gn.christoffel_000 hx]

/-- Velocity gradient of `∂_0` in Gaussian normal coordinates: `B^0_{j+1} = 0`. -/
theorem velGrad_normalUnit_0j {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (j : Fin m) :
    gn.toMetricField.velGrad normalUnit 0 j.succ x = 0 := by
  unfold MetricField.velGrad MetricField.covDerivVector normalUnit
  rw [Fin.sum_univ_succ]
  simp [gn.christoffel_0i0 hx j]

/-- Velocity gradient of `∂_0` in Gaussian normal coordinates: `B^{i+1}_0 = 0`. -/
theorem velGrad_normalUnit_i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.velGrad normalUnit i.succ 0 x = 0 := by
  unfold MetricField.velGrad MetricField.covDerivVector normalUnit
  rw [Fin.sum_univ_succ]
  simp [gn.christoffel_i00 hx i]

/-- Velocity gradient of `∂_0` in Gaussian normal coordinates: `B^{i+1}_{j+1} = K^i_j`. -/
theorem velGrad_normalUnit_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.velGrad normalUnit i.succ j.succ x = gn.extCurvMixed i j x := by
  unfold MetricField.velGrad MetricField.covDerivVector normalUnit
  rw [Fin.sum_univ_succ]
  simp [gn.christoffel_ij0 hx i j]

/-- The normal congruence `∂_0` in Gaussian normal coordinates is geodesic (`a^α = 0`). -/
theorem congruenceAccel_normalUnit {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (α : Fin (m + 1)) :
    gn.toMetricField.congruenceAccel normalUnit α x = 0 := by
  unfold MetricField.congruenceAccel normalUnit
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
  refine Fin.cases ?_ (fun i => ?_) α
  · exact gn.velGrad_normalUnit_00 hx
  · exact gn.velGrad_normalUnit_i0 hx i

/-- The expansion scalar of `∂_0` in Gaussian normal coordinates equals the mean curvature `K`. -/
theorem congruenceExpansion_normalUnit {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.congruenceExpansion normalUnit x = gn.meanCurv x := by
  unfold MetricField.congruenceExpansion meanCurv
  rw [Fin.sum_univ_succ, gn.velGrad_normalUnit_00 hx, zero_add]
  exact Finset.sum_congr rfl fun i _ => gn.velGrad_normalUnit_ij hx i i

/-- Lowered velocity gradient of `∂_0`: `B_{0,β} = 0`. -/
theorem velGradLower_normalUnit_0_left {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (β : Fin (m + 1)) :
    gn.toMetricField.velGradLower normalUnit 0 β x = 0 := by
  unfold MetricField.velGradLower
  rw [Fin.sum_univ_succ]
  simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero, add_zero]
  refine Fin.cases ?_ (fun j => ?_) β
  · rw [gn.velGrad_normalUnit_00 hx, mul_zero]
  · rw [gn.velGrad_normalUnit_0j hx j, mul_zero]

/-- Lowered velocity gradient of `∂_0`: `B_{α,0} = 0`. -/
theorem velGradLower_normalUnit_0_right {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (α : Fin (m + 1)) :
    gn.toMetricField.velGradLower normalUnit α 0 x = 0 := by
  unfold MetricField.velGradLower
  rw [Fin.sum_univ_succ, gn.velGrad_normalUnit_00 hx, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun k _ => by rw [gn.velGrad_normalUnit_i0 hx k, mul_zero]

/-- Lowered velocity gradient of `∂_0`: `B_{i+1,j+1} = K_{ij}`. -/
theorem velGradLower_normalUnit_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.velGradLower normalUnit i.succ j.succ x = gn.extCurv i j x := by
  unfold MetricField.velGradLower
  rw [Fin.sum_univ_succ, toMetricField_val_i0, zero_mul, zero_add]
  rw [← gn.sum_h_mul_extCurvMixed hx i j]
  exact Finset.sum_congr rfl fun k _ => by rw [toMetricField_val_ij, gn.velGrad_normalUnit_ij hx k j]

/-- The normal congruence `∂_0` is hypersurface-orthogonal (twist-free): `ω_{αβ} = 0`. -/
theorem congruenceVorticity_normalUnit {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (α β : Fin (m + 1)) :
    gn.toMetricField.congruenceVorticity normalUnit α β x = 0 := by
  have ha0 : ∀ γ : Fin (m + 1), gn.toMetricField.congruenceAccelLower normalUnit γ x = 0 := by
    intro γ
    unfold MetricField.congruenceAccelLower
    exact Finset.sum_eq_zero fun k _ => by rw [gn.congruenceAccel_normalUnit hx k, mul_zero]
  unfold MetricField.congruenceVorticity MetricField.projVelGradLower
  simp only [ha0, zero_mul, add_zero]
  refine Fin.cases ?_ (fun i => ?_) α <;> refine Fin.cases ?_ (fun j => ?_) β
  · simp [gn.velGradLower_normalUnit_0_left hx]
  · simp [gn.velGradLower_normalUnit_0_left hx, gn.velGradLower_normalUnit_0_right hx]
  · simp [gn.velGradLower_normalUnit_0_left hx, gn.velGradLower_normalUnit_0_right hx]
  · rw [gn.velGradLower_normalUnit_ij hx i j, gn.velGradLower_normalUnit_ij hx j i,
        gn.extCurv_symm hx i j]
    ring

/-- The squared shear scalar of `∂_0` equals `gn.shearNormSq`. -/
theorem congruenceShearSq_normalUnit {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.congruenceShearSq normalUnit x = gn.shearNormSq x := by
  have ha0 : ∀ γ : Fin (m + 1), gn.toMetricField.congruenceAccelLower normalUnit γ x = 0 := by
    intro γ
    unfold MetricField.congruenceAccelLower
    exact Finset.sum_eq_zero fun k _ => by rw [gn.congruenceAccel_normalUnit hx k, mul_zero]
  have hσ_ij : ∀ i j : Fin m,
      gn.toMetricField.congruenceShear normalUnit i.succ j.succ x = gn.shear i j x := by
    intro i j
    unfold MetricField.congruenceShear MetricField.projVelGradLower MetricField.projTensor shear
    simp only [ha0, add_zero, gn.lowerVec_normalUnit_succ, mul_zero,
      toMetricField_val_ij, gn.velGradLower_normalUnit_ij hx, gn.extCurv_symm hx j i,
      gn.congruenceExpansion_normalUnit hx]
    have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hcast]
    ring
  unfold MetricField.congruenceShearSq
  rw [Fin.sum_univ_succ]
  have h0_first :
      ∑ β : Fin (m + 1), ∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
        gn.toMetricField.inv x 0 γ * gn.toMetricField.inv x β δ *
          gn.toMetricField.congruenceShear normalUnit 0 β x *
          gn.toMetricField.congruenceShear normalUnit γ δ x = 0 := by
    refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun γ _ =>
      Finset.sum_eq_zero fun δ _ => ?_
    have hσ0 : gn.toMetricField.congruenceShear normalUnit 0 β x = 0 := by
      unfold MetricField.congruenceShear MetricField.projVelGradLower MetricField.projTensor
      simp only [ha0, zero_mul, add_zero, gn.velGradLower_normalUnit_0_left hx,
        gn.velGradLower_normalUnit_0_right hx]
      refine Fin.cases ?_ (fun j => ?_) β
      · simp [toMetricField_val_00, gn.lowerVec_normalUnit_zero]
      · simp [toMetricField_val_0i, gn.lowerVec_normalUnit_succ]
    rw [hσ0, mul_zero, zero_mul]
  rw [h0_first, zero_add]
  have hspatial : ∀ i : Fin m,
      ∑ β : Fin (m + 1), ∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
          gn.toMetricField.inv x i.succ γ * gn.toMetricField.inv x β δ *
            gn.toMetricField.congruenceShear normalUnit i.succ β x *
            gn.toMetricField.congruenceShear normalUnit γ δ x =
        ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          gn.hInv x i k * gn.hInv x j l * gn.shear i j x * gn.shear k l x := by
    intro i
    rw [Fin.sum_univ_succ]
    have hβ0 :
        ∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
          gn.toMetricField.inv x i.succ γ * gn.toMetricField.inv x 0 δ *
            gn.toMetricField.congruenceShear normalUnit i.succ 0 x *
            gn.toMetricField.congruenceShear normalUnit γ δ x = 0 := by
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => ?_
      have hσ0 : gn.toMetricField.congruenceShear normalUnit i.succ 0 x = 0 := by
        unfold MetricField.congruenceShear MetricField.projVelGradLower MetricField.projTensor
        simp [ha0, gn.velGradLower_normalUnit_0_left hx, gn.velGradLower_normalUnit_0_right hx,
          toMetricField_val_i0, gn.lowerVec_normalUnit_succ]
      rw [hσ0, mul_zero, zero_mul]
    rw [hβ0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [gn.toMetricField_inv_i0 hx, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [gn.toMetricField_inv_i0 hx, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gn.toMetricField_inv_ij hx i k, gn.toMetricField_inv_ij hx j l, hσ_ij i j, hσ_ij k l]
  simp_rw [hspatial]
  unfold shearNormSq shearMixed
  calc
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        gn.hInv x i k * gn.hInv x j l * gn.shear i j x * gn.shear k l x
      = ∑ k : Fin m, ∑ j : Fin m,
          (∑ i : Fin m, gn.hInv x k i * gn.shear i j x) *
          (∑ l : Fin m, gn.hInv x j l * gn.shear l k x) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [gn.hInv_symm_apply hx i k, gn.shear_symm hx k l]
        ring

/-- **Recovery of the Gaussian-normal Raychaudhuri equation** from `MetricField.general_raychaudhuri`:
for `gn : GaussianNormalMetric m (-1)` (`1 ≤ m`) and `u = ∂_0`, specializing
`general_raychaudhuri` recovers `∂_0 θ = -R_{00} - (1 / m) θ² - σ_{ij} σ^{ij}`. -/
theorem gaussianNormal_raychaudhuri_from_general (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ gn.domain) (hg : gn.toMetricField.IsSmooth 2) :
    partialDeriv 0 gn.expansion x =
      -gn.toMetricField.ricci 0 0 x -
        (1 / (m : ℝ)) * (gn.expansion x) ^ 2 - gn.shearNormSq x := by
  have hu_c2 : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => normalUnit y α) gn.toMetricField.domain :=
    fun _ => contDiffOn_const
  have hgen := gn.toMetricField.general_raychaudhuri (by omega : 2 ≤ m + 1) hx hg hu_c2
    (fun y _ => gn.normalUnit_isUnitTimelike y)
  have hlhs :
      ∑ μ : Fin (m + 1), normalUnit x μ *
          partialDeriv μ (gn.toMetricField.congruenceExpansion normalUnit) x =
        partialDeriv 0 gn.expansion x := by
    rw [Fin.sum_univ_succ]
    simp only [normalUnit, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero,
      add_zero, one_mul]
    exact partialDeriv_congr_on 0 gn.isOpen_domain hx fun y hy =>
      gn.congruenceExpansion_normalUnit hy
  have hric :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          gn.toMetricField.ricci μ ν x * normalUnit x μ * normalUnit x ν =
        gn.toMetricField.ricci 0 0 x := by
    rw [Fin.sum_univ_succ]
    simp only [normalUnit, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_succ]
    simp
  have hdiv_a :
      ∑ μ : Fin (m + 1), gn.toMetricField.covDerivVector
          (fun y a => gn.toMetricField.congruenceAccel normalUnit a y) μ μ x = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    unfold MetricField.covDerivVector
    have hpd : partialDeriv μ (fun y => gn.toMetricField.congruenceAccel normalUnit μ y) x = 0 := by
      rw [partialDeriv_congr_on μ gn.isOpen_domain hx fun y hy => gn.congruenceAccel_normalUnit hy μ]
      simp
    have hsum : ∑ σ : Fin (m + 1),
        gn.toMetricField.christoffel μ μ σ x *
          gn.toMetricField.congruenceAccel normalUnit σ x = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [gn.congruenceAccel_normalUnit hx σ, mul_zero]
    rw [hpd, hsum, add_zero]
  have hω : gn.toMetricField.congruenceVorticitySq normalUnit x = 0 := by
    unfold MetricField.congruenceVorticitySq
    exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [gn.congruenceVorticity_normalUnit hx α β, mul_zero, zero_mul]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hlhs, hric, hdiv_a, hω, gn.congruenceExpansion_normalUnit hx,
      gn.congruenceShearSq_normalUnit hx, hcast] at hgen
  change partialDeriv 0 gn.expansion x =
    -gn.toMetricField.ricci 0 0 x - (1 / (m : ℝ)) * (gn.meanCurv x) ^ 2 - gn.shearNormSq x
  rw [hgen]
  ring

end GaussianNormalMetric

end PseudoRiemannian
