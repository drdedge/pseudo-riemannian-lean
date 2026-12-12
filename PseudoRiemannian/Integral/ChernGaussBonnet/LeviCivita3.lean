import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4

/-!
# 3D Levi-Civita symbol and contraction identities

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- The 3D Levi-Civita symbol `ε_{ijk} ∈ {-1, 0, 1}`: the sign of the permutation
`m ↦ ![i, j, k] m` if `(i, j, k)` are pairwise distinct, and `0` otherwise. -/
noncomputable def leviCivita3 (i j k : Fin 3) : ℝ :=
  if h : Function.Bijective ![i, j, k] then
    (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k] h) : ℝ)
  else 0


private def fin3FunEquiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun f := (f 0, f 1, f 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-! ### 6. Gaussian-normal Myers–Chern boundary density (Theorem 3) -/

/-- `leviCivita3` evaluated on a permutation `π : Equiv.Perm (Fin 3)` equals `sign π`. -/
theorem leviCivita3_perm (π : Equiv.Perm (Fin 3)) :
    leviCivita3 (π 0) (π 1) (π 2) = (Equiv.Perm.sign π : ℝ) := by
  have hf : ![π 0, π 1, π 2] = (π : Fin 3 → Fin 3) := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita3
  rw [dite_eq_left (hf ▸ π.bijective)]
  have heq : Equiv.ofBijective ![π 0, π 1, π 2] (hf ▸ π.bijective) = π :=
    Equiv.ext fun i => congrFun hf i
  rw [heq]

/-- `leviCivita3 0 1 2 = 1`. -/
@[simp]
theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by
  simpa using leviCivita3_perm 1

/-- Permuting the 3 arguments of `leviCivita3` by `τ : Equiv.Perm (Fin 3)` multiplies by `sign τ`. -/
theorem leviCivita3_comp_perm (a b c : Fin 3) (τ : Equiv.Perm (Fin 3)) :
    leviCivita3 (![a, b, c] (τ 0)) (![a, b, c] (τ 1)) (![a, b, c] (τ 2)) =
      (Equiv.Perm.sign τ : ℝ) * leviCivita3 a b c := by
  have hvec : ![ ![a, b, c] (τ 0), ![a, b, c] (τ 1), ![a, b, c] (τ 2)] = ![a, b, c] ∘ τ := by
    ext i; fin_cases i <;> rfl
  unfold leviCivita3
  by_cases h : Function.Bijective ![a, b, c]
  · have h' : Function.Bijective (![a, b, c] ∘ τ) := h.comp τ.bijective
    rw [dite_eq_left (hvec ▸ h'), dite_eq_left h]
    have heq : Equiv.ofBijective _ (hvec ▸ h') = (Equiv.ofBijective ![a, b, c] h) * τ :=
      Equiv.ext fun i => congrFun hvec i
    rw [heq, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have h' : ¬Function.Bijective (![a, b, c] ∘ τ) := fun hc =>
      h (by simpa [Function.comp_assoc] using hc.comp τ.symm.bijective)
    rw [dite_eq_right (hvec ▸ h'), dite_eq_right h, mul_zero]

/-- Antisymmetry of `leviCivita3` in slots `(0, 1)`. -/
theorem leviCivita3_swap01 (a b c : Fin 3) :
    leviCivita3 b a c = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (0 : Fin 3) 1)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  simpa [hsign, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using h

/-- Antisymmetry of `leviCivita3` in slots `(1, 2)`. -/
theorem leviCivita3_swap12 (a b c : Fin 3) :
    leviCivita3 a c b = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (1 : Fin 3) 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  simpa [hsign, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using h

/-- Antisymmetry of `leviCivita3` in slots `(0, 2)`. -/
theorem leviCivita3_swap02 (a b c : Fin 3) :
    leviCivita3 c b a = -leviCivita3 a b c := by
  have h := leviCivita3_comp_perm a b c (Equiv.swap (0 : Fin 3) 2)
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num
  simpa [hsign, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h

/-- `leviCivita3` vanishes whenever two arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq01 {a b c : Fin 3} (h : a = b) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap01 a a c; linarith

/-- `leviCivita3` vanishes whenever the last two arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq12 {a b c : Fin 3} (h : b = c) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap12 a b b; linarith

/-- `leviCivita3` vanishes whenever the first and last arguments coincide. -/
theorem leviCivita3_eq_zero_of_eq02 {a b c : Fin 3} (h : a = c) : leviCivita3 a b c = 0 := by
  subst h; have := leviCivita3_swap02 a b a; linarith

/-- Embedding of `leviCivita3` into `leviCivita4` with first slot `0`:
`leviCivita4 0 p.succ q.succ r.succ = leviCivita3 p q r`. -/
theorem leviCivita4_zero_succ (p q r : Fin 3) :
    leviCivita4 0 p.succ q.succ r.succ = leviCivita3 p q r := by
  by_cases hpq : p = q
  · subst hpq
    rw [leviCivita3_eq_zero_of_eq01 rfl]
    have := leviCivita4_swap12 0 p.succ p.succ r.succ; linarith
  by_cases hqr : q = r
  · subst hqr
    rw [leviCivita3_eq_zero_of_eq12 rfl]
    have := leviCivita4_swap23 0 p.succ q.succ q.succ; linarith
  by_cases hpr : p = r
  · subst hpr
    rw [leviCivita3_eq_zero_of_eq02 rfl]
    have h1 := leviCivita4_swap12 0 p.succ q.succ p.succ
    have h2 := leviCivita4_swap23 0 q.succ p.succ p.succ
    linarith
  fin_cases p <;> fin_cases q <;> fin_cases r
  all_goals try contradiction
  · exact leviCivita4_0123.trans leviCivita3_012.symm
  · change leviCivita4 0 1 3 2 = leviCivita3 0 2 1
    rw [leviCivita4_swap23 0 1 2 3, leviCivita3_swap12 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 2 1 3 = leviCivita3 1 0 2
    rw [leviCivita4_swap12 0 1 2 3, leviCivita3_swap01 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 2 3 1 = leviCivita3 1 2 0
    rw [leviCivita4_swap23 0 2 1 3, leviCivita4_swap12 0 1 2 3,
        leviCivita3_swap12 1 0 2, leviCivita3_swap01 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 3 1 2 = leviCivita3 2 0 1
    rw [leviCivita4_swap12 0 1 3 2, leviCivita4_swap23 0 1 2 3,
        leviCivita3_swap01 0 2 1, leviCivita3_swap12 0 1 2, leviCivita4_0123, leviCivita3_012]
  · change leviCivita4 0 3 2 1 = leviCivita3 2 1 0
    rw [leviCivita4_swap12 0 2 3 1, leviCivita4_swap23 0 2 1 3, leviCivita4_swap12 0 1 2 3,
        leviCivita3_swap02 0 1 2, leviCivita4_0123, leviCivita3_012]; ring

/-- Expressing a 3-fold sum weighted by `leviCivita3` as a sum over `Equiv.Perm (Fin 3)`. -/
theorem sum_leviCivita3_mul (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * f i j k =
      ∑ π : Equiv.Perm (Fin 3), (Equiv.Perm.sign π : ℝ) * f (π 0) (π 1) (π 2) := by
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * f i j k =
      ∑ g : Fin 3 → Fin 3, leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2) := by
    symm
    rw [Fintype.sum_equiv fin3FunEquiv
      (fun g : Fin 3 → Fin 3 => leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2))
      (fun x : Fin 3 × Fin 3 × Fin 3 => leviCivita3 x.1 x.2.1 x.2.2 * f x.1 x.2.1 x.2.2)
      (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  rw [h1]
  have hvan : ∀ g : Fin 3 → Fin 3, ¬Function.Bijective g →
      leviCivita3 (g 0) (g 1) (g 2) * f (g 0) (g 1) (g 2) = 0 := by
    intro g hg
    have hvec : ![g 0, g 1, g 2] = g := by ext i; fin_cases i <;> rfl
    unfold leviCivita3
    rw [dite_eq_right (hvec.symm ▸ hg), zero_mul]
  rw [← Finset.sum_filter_of_ne (p := Function.Bijective)
    (fun g _ hne => by_contra fun hb => hne (hvan g hb))]
  symm
  refine Finset.sum_nbij' (fun π : Equiv.Perm (Fin 3) => (π : Fin 3 → Fin 3))
    (fun g => if h : Function.Bijective g then Equiv.ofBijective g h else 1)
    (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun π _ => by rw [dite_eq_left π.bijective]; exact Equiv.ext fun _ => rfl)
    (fun g hg => by rw [dite_eq_left (Finset.mem_filter.mp hg).2]; rfl)
    (fun π _ => by rw [leviCivita3_perm])

/-- Contraction of `leviCivita3` with three rows of a `3 × 3` matrix gives `leviCivita3 * det`:
`∑ i j k, leviCivita3 i j k * M p i * M q j * M r k = leviCivita3 p q r * M.det`. -/
theorem sum_leviCivita3_matrix_mul (M : Matrix (Fin 3) (Fin 3) ℝ) (p q r : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * M p i * M q j * M r k =
    leviCivita3 p q r * M.det := by
  have h1 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 i j k * M p i * M q j * M r k =
      ∑ π : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) := by
    have hmul : ∀ i j k : Fin 3,
        leviCivita3 i j k * M p i * M q j * M r k =
        leviCivita3 i j k * (M p i * M q j * M r k) := fun _ _ _ => by ring
    simp_rw [hmul]
    exact sum_leviCivita3_mul (fun i j k => M p i * M q j * M r k)
  rw [h1]
  by_cases hbij : Function.Bijective ![p, q, r]
  · let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![p, q, r] hbij
    have hσ0 : σ 0 = p := rfl
    have hσ1 : σ 1 = q := rfl
    have hσ2 : σ 2 = r := rfl
    have hdet : M.det = ∑ τ : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign τ : ℝ) * (M (σ 0) (τ (σ 0)) * M (σ 1) (τ (σ 1)) * M (σ 2) (τ (σ 2))) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      have hprod := Fintype.prod_equiv σ
        (fun i => M (σ i) (τ (σ i))) (fun i => Mᵀ (τ i) i) (fun _ => rfl)
      rw [← hprod, Fin.prod_univ_three]
    rw [hdet, Finset.mul_sum]
    have hlev : leviCivita3 p q r = (Equiv.Perm.sign σ : ℝ) := by
      rw [← hσ0, ← hσ1, ← hσ2]; exact leviCivita3_perm σ
    rw [hlev]
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π => ?_
    change (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
      (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign (π * σ⁻¹) : ℝ) *
        (M (σ 0) ((π * σ⁻¹) (σ 0)) * M (σ 1) ((π * σ⁻¹) (σ 1)) * M (σ 2) ((π * σ⁻¹) (σ 2))))
    have hsign : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign (π * σ⁻¹) : ℝ) =
        (Equiv.Perm.sign π : ℝ) := by
      rw [map_mul, map_inv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hinv : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hinv]
      calc (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign σ : ℝ))
          = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) * (Equiv.Perm.sign π : ℝ) := by ring
        _ = (Equiv.Perm.sign π : ℝ) := by rw [hsq, one_mul]
    have hinv : ∀ i, (π * σ⁻¹) (σ i) = π i := fun i => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hinv 0, hinv 1, hinv 2, hσ0, hσ1, hσ2, ← hsign]; ring
  · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
    rw [h0, zero_mul]
    have hnotinj : ¬Function.Injective ![p, q, r] := fun hi =>
      hbij ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨u, v, huv_eq, huv_ne⟩ := hnotinj
    have hneg :
        ∑ π : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
        - ∑ π : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap u v)) _ _ fun π => ?_
      have hsign : (Equiv.Perm.sign (π * Equiv.swap u v) : ℝ) = -(Equiv.Perm.sign π : ℝ) := by
        rw [map_mul, Equiv.Perm.sign_swap huv_ne, Units.val_mul, Int.cast_mul]; norm_num
      have hprod : M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
          M r ((π * Equiv.swap u v) 2) = M p (π 0) * M q (π 1) * M r (π 2) := by
        have h1 : M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
            M r ((π * Equiv.swap u v) 2) =
            ∏ i : Fin 3, M (![p, q, r] i) (π (Equiv.swap u v i)) := by
          rw [Fin.prod_univ_three]; rfl
        have h2 : M p (π 0) * M q (π 1) * M r (π 2) =
            ∏ i : Fin 3, M (![p, q, r] i) (π i) := by
          rw [Fin.prod_univ_three]; rfl
        rw [h1, h2]
        refine Fintype.prod_equiv (Equiv.swap u v) _ _ fun i => ?_
        refine congrArg (fun x => M x (π (Equiv.swap u v i))) ?_
        by_cases hi : i = u
        · subst hi; simp [huv_eq]
        · by_cases hi' : i = v
          · subst hi'; simp [huv_eq]
          · simp [Equiv.swap_apply_of_ne_of_ne hi hi']
      change (Equiv.Perm.sign π : ℝ) * (M p (π 0) * M q (π 1) * M r (π 2)) =
        -((Equiv.Perm.sign (π * Equiv.swap u v) : ℝ) *
          (M p ((π * Equiv.swap u v) 0) * M q ((π * Equiv.swap u v) 1) *
            M r ((π * Equiv.swap u v) 2)))
      rw [hsign, hprod]; ring
    linarith

/-- Single-index contraction of two 3D Levi-Civita symbols:
`∑ r, leviCivita3 p q r * leviCivita3 p' q' r = δ_{p p'} δ_{q q'} - δ_{p q'} δ_{q p'}`. -/
theorem sum_leviCivita3_contract2 (p q p' q' : Fin 3) :
    ∑ r : Fin 3, leviCivita3 p q r * leviCivita3 p' q' r =
      (if p = p' then (1 : ℝ) else 0) * (if q = q' then 1 else 0) -
      (if p = q' then 1 else 0) * (if q = p' then 1 else 0) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [leviCivita3_eq_zero_of_eq01 rfl, zero_mul, Finset.sum_const_zero]
    by_cases h1 : p = p' <;> by_cases h2 : p = q' <;> simp [h1, h2]
  · have hex : ∃ r₀ : Fin 3, r₀ ≠ p ∧ r₀ ≠ q := by
      fin_cases p <;> fin_cases q
      all_goals try exact absurd rfl hpq
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨r₀, hr₀p, hr₀q⟩ := hex
    have huniq : ∀ r : Fin 3, r ≠ r₀ → leviCivita3 p q r = 0 := by
      intro r hr
      have hcase : r = p ∨ r = q := by omega
      rcases hcase with rfl | rfl
      · exact leviCivita3_eq_zero_of_eq02 rfl
      · exact leviCivita3_eq_zero_of_eq12 rfl
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [huniq r hr, zero_mul]) (fun h => absurd (Finset.mem_univ r₀) h)]
    have hbij : Function.Bijective ![p, q, r₀] := by
      have hinj : Function.Injective ![p, q, r₀] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hsq : leviCivita3 p q r₀ * leviCivita3 p q r₀ = 1 := by
      unfold leviCivita3
      rw [dite_eq_left hbij]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective ![p, q, r₀] hbij)) with h | h <;>
        simp [h]
    by_cases hp' : p' = p
    · subst p'
      by_cases hq' : q' = q
      · subst q'
        simp [hsq, hpq]
      · have hq'_case : q' = p ∨ q' = r₀ := by omega
        rcases hq'_case with rfl | rfl
        · rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]; simp [Ne.symm hpq]
        · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]; simp [Ne.symm hr₀q, Ne.symm hr₀p]
    · by_cases hp'q : p' = q
      · subst p'
        by_cases hq'p : q' = p
        · subst q'
          rw [leviCivita3_swap01 p q r₀]
          simp [hpq, Ne.symm hpq]
          linarith
        · have hq'_case : q' = q ∨ q' = r₀ := by omega
          rcases hq'_case with rfl | rfl
          · rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]; simp [hpq]
          · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]; simp [hpq, Ne.symm hr₀p]
      · have hp'r : p' = r₀ := by omega
        subst p'
        rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
        simp [Ne.symm hr₀p, Ne.symm hr₀q]

/-- `∑ p q r : Fin 3, leviCivita3 p q r * leviCivita3 p q r = 6`. -/
theorem sum_leviCivita3_sq :
    ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * leviCivita3 p q r = 6 := by
  simp_rw [sum_leviCivita3_contract2]
  simp
  norm_num

/-- 3D double-Levi-Civita contraction with a matrix `M` and a doubly-antisymmetric tensor `R`:
`∑ a b d i j k, ε_{abd} ε_{ijk} M_{ai} R_{bdjk} = 2 * (∑ a, M_{aa}) * (∑ b d, R_{bdbd}) - 4 * ∑ a i d, M_{ai} R_{idad}`. -/
theorem sum_leviCivita3_double_contract (M : Fin 3 → Fin 3 → ℝ)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hR1 : ∀ b d j k, R d b j k = -R b d j k)
    (hR2 : ∀ b d j k, R b d k j = -R b d j k) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 a b d * leviCivita3 i j k * M a i * R b d j k =
    2 * (∑ a : Fin 3, M a a) * (∑ b : Fin 3, ∑ d : Fin 3, R b d b d) -
      4 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
  have hsw : ∀ x y z, leviCivita3 x y z = leviCivita3 y z x := fun x y z => by
    rw [leviCivita3_swap01 y x z, leviCivita3_swap12 y z x, neg_neg]
  -- Expand `ε_{abd} ε_{ijk}` via `sum_leviCivita3_contract2` after fixing the 3 cases of `i`
  have heps : ∀ a b d i j k : Fin 3,
      leviCivita3 a b d * leviCivita3 i j k =
        (if a = i then 1 else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) -
        (if a = j then 1 else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) +
        (if a = k then 1 else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) := by
    intro a b d i j k
    by_cases h1 : a = i
    · subst h1
      have h := sum_leviCivita3_contract2 b d j k
      by_cases h2 : a = j
      · subst h2
        rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
        by_cases h3 : a = k <;> simp [h3]
      · by_cases h3 : a = k
        · subst h3
          rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
          simp [h2]
        · have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 j k r =
              leviCivita3 b d a * leviCivita3 j k a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hjk : j = k
            · subst hjk; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrjk : r = j ∨ r = k := by omega
              rcases hrjk with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          rw [hsw a b d, hsw a j k, ← h0, h]
          simp [h2, h3]
    · by_cases h2 : a = j
      · subst h2
        rw [leviCivita3_swap01 a i k]
        by_cases h3 : a = k
        · subst h3
          rw [leviCivita3_eq_zero_of_eq02 rfl, neg_zero, mul_zero]
          simp [h1]
        · have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 i k r =
              leviCivita3 b d a * leviCivita3 i k a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hik : i = k
            · subst hik; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrik : r = i ∨ r = k := by omega
              rcases hrik with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          have h := sum_leviCivita3_contract2 b d i k
          rw [mul_neg, hsw a b d, hsw a i k, ← h0, h]
          simp [h1, h3]
      · by_cases h3 : a = k
        · subst h3
          have h0 : ∑ r : Fin 3, leviCivita3 b d r * leviCivita3 i j r =
              leviCivita3 b d a * leviCivita3 i j a := by
            refine Finset.sum_eq_single a (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ a) h)
            by_cases hij : i = j
            · subst hij; rw [leviCivita3_eq_zero_of_eq01 rfl, mul_zero]
            · have hrij : r = i ∨ r = j := by omega
              rcases hrij with rfl | rfl
              · rw [leviCivita3_eq_zero_of_eq02 rfl, mul_zero]
              · rw [leviCivita3_eq_zero_of_eq12 rfl, mul_zero]
          have h := sum_leviCivita3_contract2 b d i j
          rw [hsw a b d, ← h0, h]
          simp [h1, h2]
        · -- `a ∉ {i, j, k}`: in `Fin 3`, `{i, j, k}` cannot be bijective so `leviCivita3 i j k = 0`
          have hzero : leviCivita3 i j k = 0 := by
            have hdup : i = j ∨ j = k ∨ i = k := by omega
            rcases hdup with rfl | rfl | rfl
            · exact leviCivita3_eq_zero_of_eq01 rfl
            · exact leviCivita3_eq_zero_of_eq12 rfl
            · exact leviCivita3_eq_zero_of_eq02 rfl
          rw [hzero, mul_zero]
          simp [h1, h2, h3]
  have hterm : ∀ a b d i j k : Fin 3,
      leviCivita3 a b d * leviCivita3 i j k * M a i * R b d j k =
        ((if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k) -
        ((if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k) +
        ((if a = k then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k) := by
    intro a b d i j k; rw [heps a b d i j k]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k =
      2 * (∑ a : Fin 3, M a a) * (∑ b : Fin 3, ∑ d : Fin 3, R b d b d) := by
    have hi : ∀ a b d : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          (if a = i then (1 : ℝ) else 0) * ((if b = j then 1 else 0) * (if d = k then 1 else 0) -
            (if b = k then 1 else 0) * (if d = j then 1 else 0)) * M a i * R b d j k =
        2 * M a a * R b d b d := by
      intro a b d
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, one_mul, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ j : Fin 3, ∑ k : Fin 3,
          (if b = j then (1 : ℝ) else 0) * (if d = k then 1 else 0) * M a a * R b d j k =
          M a a * R b d b d := by
        rw [Finset.sum_eq_single b (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ b) h),
            Finset.sum_eq_single d (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ d) h)]
        simp
      have hB : ∑ j : Fin 3, ∑ k : Fin 3,
          (if b = k then (1 : ℝ) else 0) * (if d = j then 1 else 0) * M a a * R b d j k =
          M a a * R b d d b := by
        rw [Finset.sum_eq_single d (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ d) h),
            Finset.sum_eq_single b (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ b) h)]
        simp
      rw [hA, hB, hR2 b d b d]; ring
    simp_rw [hi]
    rw [show 2 * (∑ a : Fin 3, M a a) = ∑ a : Fin 3, 2 * M a a from Finset.mul_sum ..,
        Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  have hT2 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
          (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
      2 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
    have hinner2 : ∀ a b d i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          (if a = j then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = k then 1 else 0) -
            (if b = k then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
        (if b = i then (1 : ℝ) else 0) * M a i * R b d a d -
        (if d = i then (1 : ℝ) else 0) * M a i * R b d a b := by
      intro a b d i
      rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ a) h)]
      simp only [↓reduceIte, one_mul, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ k : Fin 3,
          (if b = i then (1 : ℝ) else 0) * (if d = k then 1 else 0) * M a i * R b d a k =
          (if b = i then (1 : ℝ) else 0) * M a i * R b d a d := by
        rw [Finset.sum_eq_single d (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ d) h)]
        simp
      have hB : ∑ k : Fin 3,
          (if b = k then (1 : ℝ) else 0) * (if d = i then 1 else 0) * M a i * R b d a k =
          (if d = i then (1 : ℝ) else 0) * M a i * R b d a b := by
        rw [Finset.sum_eq_single b (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ b) h)]
        simp
      rw [hA, hB]
    simp_rw [hinner2, Finset.sum_sub_distrib]
    have h2A :
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
          (if b = i then (1 : ℝ) else 0) * M a i * R b d a d =
        ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single b (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ b) h)]
      simp
    have h2B :
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
          (if d = i then (1 : ℝ) else 0) * M a i * R b d a b =
        - ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
      have hstep : ∀ a : Fin 3,
          ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
            (if d = i then (1 : ℝ) else 0) * M a i * R b d a b =
          - ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d := by
        intro a
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
        simp only [↓reduceIte, one_mul, hR1 i d a d]; ring
      simp_rw [hstep, Finset.sum_neg_distrib]
    rw [h2A, h2B]; ring
  have hT3 :
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (if a = k then (1 : ℝ) else 0) * ((if b = i then 1 else 0) * (if d = j then 1 else 0) -
          (if b = j then 1 else 0) * (if d = i then 1 else 0)) * M a i * R b d j k =
      - (2 * ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, M a i * R i d a d) := by
    rw [← hT2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR2 b d k j]; ring
  rw [hT1, hT2, hT3]; ring

end PseudoRiemannian
