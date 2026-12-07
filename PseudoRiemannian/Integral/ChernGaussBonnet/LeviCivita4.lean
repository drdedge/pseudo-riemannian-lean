import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Integral.VolumeDivergence

/-!
# 4D Gauss–Bonnet scalar density, orthonormal volume density, and 4D Levi-Civita symbol

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. 4D Gauss–Bonnet scalar density and volume density for orthonormal coframes -/

namespace MetricField

/-- The 4D Gauss–Bonnet (Euler) scalar curvature density:
`𝒢(x) = R_{αβμν} R^{αβμν} - 4 R_{μν} R^{μν} + R²`. -/
noncomputable def gaussBonnetDensity (g : MetricField 4) (x : Fin 4 → ℝ) : ℝ :=
  g.kretschmann x -
    4 * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      g.inv x μ α * g.inv x ν β * g.ricci μ ν x * g.ricci α β x) +
    (g.scalarCurvature x) ^ 2

end MetricField

namespace OrthonormalCoframe

/-- Determinant of `etaMatrix n s` equals `s`. -/
theorem det_etaMatrix (n : ℕ) (s : ℝ) : (etaMatrix n s).det = s := by
  unfold etaMatrix
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- Metric determinant in terms of an orthonormal coframe: `det g = s * (det e)^2`. -/
theorem det_metric_eq {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    (g.val x).det = s * (e.coframe x).det ^ 2 := by
  rw [e.metric_matrix_eq hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_etaMatrix]
  ring

/-- Volume density in terms of an orthonormal coframe: `√|det g| = |det e|`. -/
theorem volDensity_eq_abs_det {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    g.volDensity x = |(e.coframe x).det| := by
  unfold MetricField.volDensity
  rw [e.det_metric_eq hx, abs_mul]
  have hs_abs : |s| = 1 := by
    have hsq : |s| ^ 2 = 1 := by rw [sq_abs, e.hs]
    nlinarith [abs_nonneg s]
  rw [hs_abs, one_mul, abs_pow, Real.sqrt_sq (abs_nonneg _)]

/-- For an oriented orthonormal coframe (`0 < det e`), `det e = √|det g|`. -/
theorem det_eq_volDensity {n : ℕ} {g : MetricField (n + 1)} {s : ℝ}
    (e : OrthonormalCoframe n g s) {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (hpos : 0 < (e.coframe x).det) :
    (e.coframe x).det = g.volDensity x := by
  rw [e.volDensity_eq_abs_det hx, abs_of_pos hpos]

end OrthonormalCoframe

/-! ### 2. 4D and 3D Levi-Civita symbols -/

/-- The 4D Levi-Civita symbol `ε_{abcd} ∈ {-1, 0, 1}`: the sign of the permutation
`i ↦ ![a, b, c, d] i` if `(a, b, c, d)` are pairwise distinct, and `0` otherwise. -/
noncomputable def leviCivita4 (a b c d : Fin 4) : ℝ :=
  if h : Function.Bijective ![a, b, c, d] then
    (Equiv.Perm.sign (Equiv.ofBijective ![a, b, c, d] h) : ℝ)
  else 0


private def fin4FunEquiv : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl


/-- `leviCivita4` evaluated on a permutation `π : Equiv.Perm (Fin 4)` equals `sign π`. -/
theorem leviCivita4_perm (π : Equiv.Perm (Fin 4)) :
    leviCivita4 (π 0) (π 1) (π 2) (π 3) = (Equiv.Perm.sign π : ℝ) := by
  have hf : ![π 0, π 1, π 2, π 3] = (π : Fin 4 → Fin 4) := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita4
  rw [dite_eq_left (hf ▸ π.bijective)]
  have heq : Equiv.ofBijective ![π 0, π 1, π 2, π 3] (hf ▸ π.bijective) = π :=
    Equiv.ext fun i => congrFun hf i
  rw [heq]

/-- `leviCivita4 0 1 2 3 = 1`. -/
@[simp]
theorem leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  simpa using leviCivita4_perm 1

/-- Permuting the 4 arguments of `leviCivita4` by `τ : Equiv.Perm (Fin 4)` multiplies by `sign τ`. -/
theorem leviCivita4_comp_perm (a b c d : Fin 4) (τ : Equiv.Perm (Fin 4)) :
    leviCivita4 (![a, b, c, d] (τ 0)) (![a, b, c, d] (τ 1))
      (![a, b, c, d] (τ 2)) (![a, b, c, d] (τ 3)) =
      (Equiv.Perm.sign τ : ℝ) * leviCivita4 a b c d := by
  have hvec : ![ ![a, b, c, d] (τ 0), ![a, b, c, d] (τ 1),
      ![a, b, c, d] (τ 2), ![a, b, c, d] (τ 3)] = ![a, b, c, d] ∘ τ := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita4
  by_cases h : Function.Bijective ![a, b, c, d]
  · have h' : Function.Bijective (![a, b, c, d] ∘ τ) := h.comp τ.bijective
    rw [dite_eq_left (hvec ▸ h'), dite_eq_left h]
    have heq : Equiv.ofBijective _ (hvec ▸ h') =
        (Equiv.ofBijective ![a, b, c, d] h) * τ :=
      Equiv.ext fun i => congrFun hvec i
    rw [heq, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have h' : ¬ Function.Bijective (![a, b, c, d] ∘ τ) := by
      intro hc
      apply h
      have : ![a, b, c, d] = (![a, b, c, d] ∘ τ) ∘ τ.symm := by ext i; simp
      rw [this]
      exact hc.comp τ.symm.bijective
    rw [dite_eq_right (hvec ▸ h'), dite_eq_right h, mul_zero]

/-- Swapping the first two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap01 (a b c d : Fin 4) :
    leviCivita4 b a c d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 0 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  simpa [hsign, h2, h3] using h

/-- Swapping the middle two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap12 (a b c d : Fin 4) :
    leviCivita4 a c b d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 1 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have h3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  simpa [hsign, h0, h3] using h

/-- Swapping the last two arguments of `leviCivita4` negates it. -/
theorem leviCivita4_swap23 (a b c d : Fin 4) :
    leviCivita4 a b d c = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 2 3)
  have hsign : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  simpa [hsign, h0, h1] using h

/-- Swapping arguments 0 and 2 of `leviCivita4` negates it. -/
theorem leviCivita4_swap02 (a b c d : Fin 4) :
    leviCivita4 c b a d = -leviCivita4 a b c d := by
  have h := leviCivita4_comp_perm a b c d (Equiv.swap 0 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have h1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have h3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  simpa [hsign, h1, h3] using h

/-- Swapping the first pair `(a, b)` with the second pair `(c, d)` preserves `leviCivita4`. -/
theorem leviCivita4_swap_pairs (a b c d : Fin 4) :
    leviCivita4 c d a b = leviCivita4 a b c d := by
  rw [leviCivita4_swap02, leviCivita4_swap12, leviCivita4_swap23, leviCivita4_swap12]
  ring

/-- `leviCivita4` vanishes if any two of its arguments coincide. -/
theorem leviCivita4_eq_zero_of_eq {a b c d : Fin 4} {i j : Fin 4} (hij : i ≠ j)
    (heq : ![a, b, c, d] i = ![a, b, c, d] j) :
    leviCivita4 a b c d = 0 := by
  unfold leviCivita4
  rw [dite_eq_right]
  intro hbij
  exact hij (hbij.1 heq)

/-- Contracting a 4-index function against `leviCivita4` equals the signed sum over `Perm (Fin 4)`. -/
theorem sum_leviCivita4_mul (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4, leviCivita4 p q r t * F p q r t =
      ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) * F (π 0) (π 1) (π 2) (π 3) := by
  let g : (Fin 4 → Fin 4) → ℝ := fun f =>
    leviCivita4 (f 0) (f 1) (f 2) (f 3) * F (f 0) (f 1) (f 2) (f 3)
  have h1 : ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 p q r t * F p q r t =
      ∑ f : Fin 4 → Fin 4, g f := by
    symm
    rw [Fintype.sum_equiv fin4FunEquiv g (fun x => leviCivita4 x.1 x.2.1 x.2.2.1 x.2.2.2 *
        F x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  rw [h1]
  classical
  have hsupp : ∑ f : Fin 4 → Fin 4, g f =
      ∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Fin 4 => Function.Bijective f), g f := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hvec : ![f 0, f 1, f 2, f 3] = f := by ext i; fin_cases i <;> rfl
    simp only [g, leviCivita4, hvec, dite_eq_right hf, zero_mul]
  rw [hsupp]
  symm
  refine Finset.sum_nbij (fun π : Equiv.Perm (Fin 4) => (π : Fin 4 → Fin 4)) ?_ ?_ ?_ ?_
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact π.bijective
  · intro π₁ _ π₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f hf, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro π _
    simp only [g, leviCivita4_perm]

/-- Contracting `leviCivita4 a b c d * leviCivita4 p q r t` against `F p q r t` equals
the signed sum over `σ : Equiv.Perm (Fin 4)` permuting `![a, b, c, d]`. -/
theorem sum_leviCivita4_mul_leviCivita4 (a b c d : Fin 4)
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 a b c d * leviCivita4 p q r t * F p q r t =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
          (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
  by_cases h : Function.Bijective ![a, b, c, d]
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![a, b, c, d] h
    have hπ : ∀ i : Fin 4, π i = ![a, b, c, d] i := fun _ => rfl
    have hlc : leviCivita4 a b c d = (Equiv.Perm.sign π : ℝ) := by
      unfold leviCivita4
      rw [dite_eq_left h]
    rw [hlc]
    have hmul : ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          (Equiv.Perm.sign π : ℝ) * leviCivita4 p q r t * F p q r t =
        (Equiv.Perm.sign π : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 p q r t * F p q r t := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul, sum_leviCivita4_mul F, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π).symm _ _ fun τ => ?_
    simp only [Equiv.mulLeft_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply, ← hπ]
    rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign π)⁻¹ : ℤˣ) = Equiv.Perm.sign π := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
    rw [hinv]
    have hcancel : ∀ i : Fin 4, π (π⁻¹ (τ i)) = τ i := fun i => by simp
    simp only [hcancel]
    ring
  · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right h]
    simp only [h0, zero_mul, Finset.sum_const_zero]
    have hnot_inj : ¬ Function.Injective ![a, b, c, d] :=
      fun hinj => h ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hij⟩
    let sw : Equiv.Perm (Fin 4) := Equiv.swap i j
    have hsw_apply : ∀ k : Fin 4, ![a, b, c, d] (sw k) = ![a, b, c, d] k := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [sw, heq]
      · by_cases hkj : k = j
        · subst hkj; simp [sw, heq]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hneg : ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) =
        - ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun σ => ?_
      change (Equiv.Perm.sign σ : ℝ) *
          F (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))
            (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) =
        -((Equiv.Perm.sign (sw * σ) : ℝ) *
          F (![a, b, c, d] (sw (σ 0))) (![a, b, c, d] (sw (σ 1)))
            (![a, b, c, d] (sw (σ 2))) (![a, b, c, d] (sw (σ 3))))
      simp only [hsw_apply, map_mul, Units.val_mul, Int.cast_mul]
      rw [show Equiv.Perm.sign sw = -1 from Equiv.Perm.sign_swap hij]
      norm_num
    linarith

/-- Determinant identity for the 4D Levi-Civita symbol:
`∑ μ ν ρ σ, ε_{μνρσ} A_{pμ} A_{qν} A_{rρ} A_{tσ} = ε_{pqrt} * det A`. -/
theorem sum_leviCivita4_matrix_mul (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r t : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
      leviCivita4 p q r t * A.det := by
  have h1 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
      ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
        (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) := by
    have hmul : ∀ μ ν ρ σ : Fin 4,
        leviCivita4 μ ν ρ σ * A p μ * A q ν * A r ρ * A t σ =
        leviCivita4 μ ν ρ σ * (A p μ * A q ν * A r ρ * A t σ) := fun _ _ _ _ => by ring
    simp_rw [hmul]
    exact sum_leviCivita4_mul (fun μ ν ρ σ => A p μ * A q ν * A r ρ * A t σ)
  rw [h1]
  by_cases h : Function.Bijective ![p, q, r, t]
  · let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![p, q, r, t] h
    have hτ0 : τ 0 = p := rfl
    have hτ1 : τ 1 = q := rfl
    have hτ2 : τ 2 = r := rfl
    have hτ3 : τ 3 = t := rfl
    have hlc : leviCivita4 p q r t = (Equiv.Perm.sign τ : ℝ) := by
      unfold leviCivita4; rw [dite_eq_left h]
    rw [hlc, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun π => ?_
    change (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
      (Equiv.Perm.sign τ : ℝ) *
        (Equiv.Perm.sign (π * τ⁻¹) • ∏ i : Fin 4, A i ((π * τ⁻¹) i))
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_inv, Units.val_mul, Int.cast_mul]
    have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
    rw [hinv]
    have hprod : ∏ i : Fin 4, A i ((π * τ⁻¹) i) =
        A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
      rw [← Fintype.prod_equiv τ (fun j => A (τ j) (π j)) (fun i => A i ((π * τ⁻¹) i))
          (fun j => by simp)]
      rw [Fin.prod_univ_four, hτ0, hτ1, hτ2, hτ3]
    rw [hprod]
    have hsq : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
    calc
      (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))
        = (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            ((Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))) := by
          rw [hsq, one_mul]
      _ = (Equiv.Perm.sign τ : ℝ) * ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign τ : ℝ) *
            (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3))) := by ring
  · have h0 : leviCivita4 p q r t = 0 := by unfold leviCivita4; rw [dite_eq_right h]
    rw [h0, zero_mul]
    have hnot_inj : ¬ Function.Injective ![p, q, r, t] :=
      fun hinj => h ((Finite.injective_iff_bijective).mp hinj)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hij⟩
    let sw : Equiv.Perm (Fin 4) := Equiv.swap i j
    have hprod_eq : ∀ π : Equiv.Perm (Fin 4),
        A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3)) =
        A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
      intro π
      have hsw : ∀ k : Fin 4, ![p, q, r, t] (sw k) = ![p, q, r, t] k := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [sw, heq]
        · by_cases hkj : k = j
          · subst hkj; simp [sw, heq]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hki hkj]
      calc
        A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3))
          = ∏ k : Fin 4, A (![p, q, r, t] k) (π (sw k)) := by
            rw [Fin.prod_univ_four]; rfl
        _ = ∏ k : Fin 4, A (![p, q, r, t] (sw k)) (π (sw k)) := by
            refine Finset.prod_congr rfl fun k _ => by rw [hsw k]
        _ = ∏ k : Fin 4, A (![p, q, r, t] k) (π k) :=
            Fintype.prod_equiv sw _ _ (fun _ => rfl)
        _ = A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3) := by
            rw [Fin.prod_univ_four]; rfl
    have hneg : ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
          (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
        - ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) *
          (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun π => ?_
      change (Equiv.Perm.sign π : ℝ) * (A p (π 0) * A q (π 1) * A r (π 2) * A t (π 3)) =
        -((Equiv.Perm.sign (π * sw) : ℝ) *
          (A p (π (sw 0)) * A q (π (sw 1)) * A r (π (sw 2)) * A t (π (sw 3))))
      rw [hprod_eq π, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_swap hij]
      norm_num
    linarith

end PseudoRiemannian
