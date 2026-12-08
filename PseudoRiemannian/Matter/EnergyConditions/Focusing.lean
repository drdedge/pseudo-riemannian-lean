import PseudoRiemannian.Matter.EnergyConditions.Basic
import PseudoRiemannian.Hypersurface.GeneralRaychaudhuri

/-!
# Raychaudhuri Focusing Theorem from the Strong Energy Condition

Combining the Strong Energy Condition (`MetricField.SatisfiesSEC`) with the Einstein field
equations `G_{μν} = κ² T_{μν}` (`ricci_u_u_nonneg_of_sec`) and `MetricField.general_raychaudhuri`
yields `u^μ ∂_μ θ ≤ -θ² / (n - 1)` for irrotational geodesic congruences:

* `MetricField.ricci_contract_nonneg_of_sec`
* `MetricField.ricci_u_u_nonneg_of_sec`
* `MetricField.raychaudhuri_focusing_of_sec`
* `MetricField.congruenceShearSq_nonneg`
* `MetricField.raychaudhuri_focusing_of_sec_orthonormal`
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

/-! ### 6. Raychaudhuri Focusing Theorem from SEC -/

variable {n : ℕ} (g : MetricField n)

/-- Under the Einstein field equations `G_{μν} = κ² T_{μν}` in dimension `n ≥ 3`,
the Strong Energy Condition implies `R_{μν} v^μ v^ν ≥ 0` for every timelike vector `v`. -/
theorem ricci_contract_nonneg_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) {v : Fin n → ℝ} (hv : g.IsTimelike x v) :
    0 ≤ ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * v μ * v ν := by
  have hn2 : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hE0 : ∀ μ ν : Fin n, g.einstein μ ν x + 0 * g.val x μ ν = κ ^ 2 * T μ ν x := by
    intro μ ν; simpa using hE μ ν
  have hR := g.einstein_trace_identity hx hn2 hE0
  have hric : ∀ μ ν : Fin n,
      g.ricci μ ν x =
        κ ^ 2 * (T μ ν x - (1 / ((n : ℝ) - 2)) * g.traceTensor02 T x * g.val x μ ν) := by
    intro μ ν
    have hEμν := hE μ ν
    unfold einstein at hEμν
    rw [hR] at hEμν
    have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hn2
    field_simp [hn2'] at hEμν ⊢
    linarith
  have hsum :
      ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * v μ * v ν =
        κ ^ 2 * (contract02 T x v v -
          (1 / ((n : ℝ) - 2)) * g.traceTensor02 T x * g.inner x v v) := by
    have hsplit : ∀ μ ν : Fin n,
        g.ricci μ ν x * v μ * v ν =
          κ ^ 2 * (T μ ν x * v μ * v ν) -
          (κ ^ 2 * ((1 / ((n : ℝ) - 2)) * g.traceTensor02 T x)) * (g.val x μ ν * v μ * v ν) := by
      intro μ ν; rw [hric μ ν]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold contract02 inner
    ring
  rw [hsum]
  exact mul_nonneg (sq_nonneg κ) (hsec v hv)

/-- Under the Einstein field equations `G_{μν} = κ² T_{μν}` in dimension `n ≥ 3`,
the Strong Energy Condition implies the timelike convergence condition `R_{μν} u^μ u^ν ≥ 0`
for every unit timelike vector `u`. -/
theorem ricci_u_u_nonneg_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) :
    0 ≤ ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * u x μ * u x ν :=
  g.ricci_contract_nonneg_of_sec hn hx hE hsec hu.isTimelike

/-- **Raychaudhuri focusing theorem from SEC**:
for a `C^2` irrotational (`ω = 0`) geodesic (`a = 0`) unit timelike congruence `u` on a `C^2`
metric `g` (`n ≥ 3`) with nonnegative shear squared (`0 ≤ σ²`) solving `G_{μν} = κ² T_{μν}` with
SEC at `x`, the expansion satisfies `u^μ ∂_μ θ ≤ -θ² / (n - 1)`. -/
theorem raychaudhuri_focusing_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin n, g.congruenceAccel u α y = 0)
    (hirrot : ∀ α β : Fin n, g.congruenceVorticity u α β x = 0)
    (hσ : 0 ≤ g.congruenceShearSq u x)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) :
    ∑ μ : Fin n, u x μ * partialDeriv μ (g.congruenceExpansion u) x ≤
      -(g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) := by
  have hray := g.general_raychaudhuri (by omega) hx hg hu hu_unit
  have hω : g.congruenceVorticitySq u x = 0 := by
    unfold congruenceVorticitySq
    exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [hirrot α β, mul_zero, zero_mul]
  have hdiv_a :
      ∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    unfold covDerivVector
    have hpd : partialDeriv μ (fun y => g.congruenceAccel u μ y) x = 0 := by
      rw [partialDeriv_congr_on μ g.isOpen_domain hx fun y hy => hgeod y hy μ]
      simp
    have hsum : ∑ σ : Fin n, g.christoffel μ μ σ x * g.congruenceAccel u σ x = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hgeod x hx σ, mul_zero]
    rw [hpd, hsum, add_zero]
  have hric := g.ricci_u_u_nonneg_of_sec hn hx hE hsec (hu_unit x hx)
  rw [hray, hω, hdiv_a]
  linarith

end MetricField

/-- Purely algebraic lemma for nonnegativity of the squared norm of a symmetric spatial tensor:
for any symmetric `m × m` array `A` and vector `w : Fin m → ℝ` with `‖w‖² ≤ 1`,
`0 ≤ (wᵀ A w)² - 2 ‖A w‖² + ‖A‖_F²`. -/
private theorem spatial_symm_tensor_normSq_nonneg {m : ℕ}
    (A : Fin m → Fin m → ℝ) (hA : ∀ i j, A i j = A j i)
    (w : Fin m → ℝ) (hw : ∑ i : Fin m, (w i) ^ 2 ≤ 1) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j) ^ 2 -
      2 * (∑ i : Fin m, (∑ j : Fin m, A i j * w j) ^ 2) +
      ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  let r : ℝ := ∑ i : Fin m, (w i) ^ 2
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hr : r = 0
  · have hw0 : ∀ i : Fin m, w i = 0 := by
      intro i
      have hsq : (w i) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => (w j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg (w i)]
      exact sq_eq_zero_iff.mp hsq
    simp only [hw0, zero_mul, mul_zero, Finset.sum_const_zero, sq, sub_zero, zero_add]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let lam : ℝ := ∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j
    let Aw : Fin m → ℝ := fun i => ∑ j : Fin m, A i j * w j
    let v : Fin m → ℝ := fun i => Aw i - (lam / r) * w i
    let Aperp : Fin m → Fin m → ℝ :=
      fun i j => A i j - (lam / r ^ 2) * w i * w j - (1 / r) * (w i * v j + v i * w j)
    have hAw_w : ∑ i : Fin m, w i * Aw i = lam := by
      dsimp [Aw, lam]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hvw : ∑ i : Fin m, v i * w i = 0 := by
      dsimp [v]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, Aw i * w i = lam := by
        rw [← hAw_w]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin m, (lam / r) * w i * w i = lam := by
        calc
          ∑ i : Fin m, (lam / r) * w i * w i
            = (lam / r) * r := by
              dsimp [r]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = lam := by field_simp [hr]
      linarith
    have hAw_sq : ∑ i : Fin m, (Aw i) ^ 2 = (∑ i : Fin m, (v i) ^ 2) + lam ^ 2 / r := by
      have hexp : ∑ i : Fin m, (v i) ^ 2 =
          (∑ i : Fin m, (Aw i) ^ 2) - 2 * (lam / r) * (∑ i : Fin m, w i * Aw i) +
            (lam / r) ^ 2 * r := by
        have hterm : ∀ i : Fin m,
            (v i) ^ 2 =
              (Aw i) ^ 2 - 2 * (lam / r) * (w i * Aw i) + (lam / r) ^ 2 * (w i) ^ 2 := by
          intro i; dsimp [v]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hexp, hAw_w]
      field_simp [hr]
      ring
    have hAv : ∑ i : Fin m, ∑ j : Fin m, A i j * w i * v j = ∑ i : Fin m, (v i) ^ 2 := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, A i j * w i * v j
          = ∑ j : Fin m, (∑ i : Fin m, A j i * w i) * v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [hA i j]
        _ = ∑ j : Fin m, (v j + (lam / r) * w j) * v j := by
            refine Finset.sum_congr rfl fun j _ => by dsimp [v, Aw]; ring
        _ = (∑ j : Fin m, (v j) ^ 2) + (lam / r) * (∑ j : Fin m, v j * w j) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin m, (v j) ^ 2 := by rw [hvw, mul_zero, add_zero]
    have hAperp_sq :
        ∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) -
            (2 / r) * (∑ i : Fin m, (v i) ^ 2) - lam ^ 2 / r ^ 2 := by
      have hterm : ∀ i j : Fin m,
          (Aperp i j) ^ 2 =
            (A i j) ^ 2 - 2 * (lam / r ^ 2) * (w i * A i j * w j) -
            2 * (1 / r) * (A i j * w i * v j) - 2 * (1 / r) * (A j i * w j * v i) +
            (lam / r ^ 2) ^ 2 * ((w i) ^ 2 * (w j) ^ 2) +
            2 * (lam / r ^ 2) * (1 / r) * ((w i) ^ 2 * (v j * w j) + (v i * w i) * (w j) ^ 2) +
            (1 / r) ^ 2 * ((w i) ^ 2 * (v j) ^ 2 + 2 * ((v i * w i) * (v j * w j)) +
              (v i) ^ 2 * (w j) ^ 2) := by
        intro i j
        dsimp [Aperp]
        rw [hA j i]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hpull : ∀ (c : ℝ) (f : Fin m → Fin m → ℝ),
          ∑ i : Fin m, ∑ j : Fin m, c * f i j = c * ∑ i : Fin m, ∑ j : Fin m, f i j := by
        intro c f
        simp_rw [← Finset.mul_sum]
      simp_rw [hpull]
      have hsum_Aji : ∑ i : Fin m, ∑ j : Fin m, A j i * w j * v i = ∑ i : Fin m, (v i) ^ 2 := by
        rw [Finset.sum_comm]; exact hAv
      have hww : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (w j) ^ 2 = r ^ 2 := by
        dsimp [r]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      have hwvw : ∑ i : Fin m, ∑ j : Fin m,
          ((w i) ^ 2 * (v j * w j) + (v i * w i) * (w j) ^ 2) = 0 := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (v j * w j) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.mul_sum, hvw, mul_zero]
        have h2 : ∑ i : Fin m, ∑ j : Fin m, (v i * w i) * (w j) ^ 2 = 0 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hvw, zero_mul]
        rw [h1, h2, add_zero]
      have hwv2 : ∑ i : Fin m, ∑ j : Fin m,
          ((w i) ^ 2 * (v j) ^ 2 + 2 * ((v i * w i) * (v j * w j)) + (v i) ^ 2 * (w j) ^ 2) =
          2 * r * ∑ i : Fin m, (v i) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have ha : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (v j) ^ 2 =
            r * ∑ j : Fin m, (v j) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        have hb : ∑ i : Fin m, ∑ j : Fin m, 2 * ((v i * w i) * (v j * w j)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, hvw, mul_zero, mul_zero]
        have hc : ∑ i : Fin m, ∑ j : Fin m, (v i) ^ 2 * (w j) ^ 2 =
            (∑ i : Fin m, (v i) ^ 2) * r := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        rw [ha, hb, hc]; ring
      rw [hAv, hsum_Aji, hww, hwvw, hwv2]
      have hlam_eq : ∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j = lam := rfl
      rw [hlam_eq]
      field_simp [hr]
      ring
    have hAperp_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hv_nonneg : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1r : 0 ≤ 1 - r := by linarith
    have hident :
        lam ^ 2 - 2 * (∑ i : Fin m, (Aw i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2) +
            (2 * (1 - r) / r) * (∑ i : Fin m, (v i) ^ 2) +
            ((1 - r) ^ 2 / r ^ 2) * lam ^ 2 := by
      rw [hAw_sq, hAperp_sq]
      field_simp [hr]
      ring
    change 0 ≤ lam ^ 2 - 2 * (∑ i : Fin m, (Aw i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2
    rw [hident]
    exact add_nonneg (add_nonneg hAperp_nonneg
      (mul_nonneg (div_nonneg (by linarith) hr_pos.le) hv_nonneg))
      (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

namespace MetricField

/-- On a Lorentzian spacetime admitting an orthonormal coframe `e : OrthonormalCoframe m g (-1)`,
the squared shear scalar `σ² = σ_{αβ} σ^{αβ}` of any `C^1` unit timelike congruence is
automatically nonnegative (`0 ≤ σ²`). -/
theorem congruenceShearSq_nonneg {m : ℕ} {g : MetricField (m + 1)}
    (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 1) {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    0 ≤ g.congruenceShearSq u x := by
  let S : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b =>
    ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      e.frame x α a * e.frame x β b * g.congruenceShear u α β x
  have hS_symm : ∀ a b : Fin (m + 1), S a b = S b a := by
    intro a b
    dsimp [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [g.congruenceShear_symm hx u β α]
    ring
  have hσ_eq : g.congruenceShearSq u x =
      (S 0 0) ^ 2 - 2 * (∑ i : Fin m, (S 0 i.succ) ^ 2) +
        ∑ i : Fin m, ∑ j : Fin m, (S i.succ j.succ) ^ 2 := by
    have hstep : g.congruenceShearSq u x =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
      unfold congruenceShearSq
      calc
        ∑ α : Fin (m + 1), ∑ β : Fin (m + 1), ∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
            g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.congruenceShear u γ δ x
          = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b *
                (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
                  e.frame x α a * e.frame x β b * g.congruenceShear u α β x) *
                (∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
                  e.frame x γ a * e.frame x δ b * g.congruenceShear u γ δ x) := by
            have h1 : ∀ α β γ δ : Fin (m + 1),
                g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x *
                  g.congruenceShear u γ δ x =
                ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                  sigDiag m (-1) a * sigDiag m (-1) b *
                    (e.frame x α a * e.frame x β b * g.congruenceShear u α β x) *
                    (e.frame x γ a * e.frame x δ b * g.congruenceShear u γ δ x) := by
              intro α β γ δ
              rw [e.inv_metric_eq hx α γ, e.inv_metric_eq hx β δ,
                  Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h1]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β; arg 2; ext γ
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs =>
              arg 2; ext α; arg 2; ext β; arg 2; ext γ
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => by ring
        _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              dsimp [S]; ring
    rw [hstep, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, sigDiag_zero, sigDiag_succ, one_mul, neg_one_mul,
      neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsym : ∑ i : Fin m, (S i.succ 0) ^ 2 = ∑ i : Fin m, (S 0 i.succ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hS_symm i.succ 0]
    linarith
  let U : Fin (m + 1) → ℝ := fun a => ∑ μ : Fin (m + 1), e.coframe x a μ * u x μ
  have hU_unit : -(U 0) ^ 2 + ∑ i : Fin m, (U i.succ) ^ 2 = -1 := by
    have h := e.inner_eq_frame hx (u x) (u x)
    rw [(hu_unit x hx).inner_self] at h
    dsimp [U]
    simp only [sq]
    linarith
  have hU0_sq : 1 ≤ (U 0) ^ 2 := by
    have : 0 ≤ ∑ i : Fin m, (U i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hU0_ne : U 0 ≠ 0 := by
    intro h0; rw [h0] at hU0_sq; norm_num at hU0_sq
  have hUS : ∀ b : Fin (m + 1), ∑ a : Fin (m + 1), U a * S a b = 0 := by
    intro b
    calc
      ∑ a : Fin (m + 1), U a * S a b
        = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), (∑ μ : Fin (m + 1),
              (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * u x μ) *
                g.congruenceShear u α β x := by
          dsimp [U, S]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          -- Move `β` (pos 4) to pos 1: (a, μ, α, β) -> (β, a, μ, α)
          conv_lhs =>
            arg 2; ext a; arg 2; ext μ
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          -- Move `α` (pos 3) to pos 1: (a, μ, α) -> (α, a, μ)
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          -- Swap `(a, μ)` -> `(μ, a)`
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), u x α * g.congruenceShear u α β x := by
          refine Finset.sum_congr rfl fun β _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          calc
            ∑ μ : Fin (m + 1),
                (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * u x μ
              = ∑ μ : Fin (m + 1), (if α = μ then (1 : ℝ) else 0) * u x μ := by
                refine Finset.sum_congr rfl fun μ _ => by rw [e.sum_frame_mul_coframe hx α μ]
            _ = u x α := by simp
      _ = 0 := by
          refine Finset.sum_eq_zero fun β _ => ?_
          rw [g.sum_u_mul_congruenceShear_eq_zero hx hg hu hu_unit β, mul_zero]
  let w : Fin m → ℝ := fun i => U i.succ / U 0
  have hw_le : ∑ i : Fin m, (w i) ^ 2 ≤ 1 := by
    have h1 : ∑ i : Fin m, (w i) ^ 2 = (∑ i : Fin m, (U i.succ) ^ 2) / (U 0) ^ 2 := by
      dsimp [w]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
    rw [h1, div_le_one (by positivity)]
    linarith
  have hS0j : ∀ j : Fin m, S 0 j.succ = -(∑ i : Fin m, S j.succ i.succ * w i) := by
    intro j
    have h0 := hUS j.succ
    rw [Fin.sum_univ_succ] at h0
    have hmul : U 0 * (S 0 j.succ + ∑ i : Fin m, S j.succ i.succ * w i) = 0 := by
      have hterm : U 0 * ∑ i : Fin m, S j.succ i.succ * w i =
          ∑ i : Fin m, U i.succ * S i.succ j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w]
        rw [hS_symm j.succ i.succ]
        field_simp [hU0_ne]
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hU0_ne
    linarith
  have hS00 : S 0 0 = ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j := by
    have h0 := hUS 0
    rw [Fin.sum_univ_succ] at h0
    have hstep : U 0 * S 0 0 = -(∑ j : Fin m, U j.succ * S 0 j.succ) := by
      have : ∑ j : Fin m, U j.succ * S j.succ 0 = ∑ j : Fin m, U j.succ * S 0 j.succ :=
        Finset.sum_congr rfl fun j _ => by rw [hS_symm j.succ 0]
      linarith
    have hmul : U 0 * (S 0 0 - ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j) = 0 := by
      have hterm : U 0 * ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j =
          -(∑ j : Fin m, U j.succ * S 0 j.succ) := by
        rw [Finset.mul_sum]
        calc
          ∑ i : Fin m, U 0 * ∑ j : Fin m, w i * S i.succ j.succ * w j
            = ∑ i : Fin m, U i.succ * ∑ j : Fin m, S i.succ j.succ * w j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [w]; field_simp [hU0_ne]
          _ = -(∑ i : Fin m, U i.succ * S 0 i.succ) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [hS0j i]; ring
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hU0_ne
    linarith
  rw [hσ_eq, hS00]
  have hS0_sq : ∑ i : Fin m, (S 0 i.succ) ^ 2 =
      ∑ i : Fin m, (∑ j : Fin m, S i.succ j.succ * w j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hS0j i, neg_sq]
  rw [hS0_sq]
  exact spatial_symm_tensor_normSq_nonneg (fun i j => S i.succ j.succ)
    (fun i j => hS_symm i.succ j.succ) w hw_le

/-- **Raychaudhuri focusing theorem on a Lorentzian orthonormal coframe**:
combines `raychaudhuri_focusing_of_sec` with `congruenceShearSq_nonneg`, requiring no external
`0 ≤ σ²` assumption. -/
theorem raychaudhuri_focusing_of_sec_orthonormal {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin (m + 1), g.congruenceAccel u α y = 0)
    (hirrot : ∀ α β : Fin (m + 1), g.congruenceVorticity u α β x = 0)
    {κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin (m + 1), g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) :
    ∑ μ : Fin (m + 1), u x μ * partialDeriv μ (g.congruenceExpansion u) x ≤
      -(g.congruenceExpansion u x) ^ 2 / (((m + 1 : ℕ) : ℝ) - 1) :=
  g.raychaudhuri_focusing_of_sec (by omega) hx hg hu hu_unit hgeod hirrot
    (g.congruenceShearSq_nonneg e hx (fun a b => (hg a b).of_le (by norm_num))
      (fun α => (hu α).of_le (by norm_num)) hu_unit)
    hE hsec

end MetricField

end PseudoRiemannian
