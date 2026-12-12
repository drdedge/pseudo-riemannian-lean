import PseudoRiemannian.Examples.FLRWCore
import PseudoRiemannian.Diagonal.Basic
import PseudoRiemannian.Basic.Atlas

/-!
# Null Ricci convergence for contracting dust FLRW

The canonical chart of the open-subset manifold `FM` is the restricted identity, so the coordinate metric of `flrw` agrees on `dom` with the
Cartesian diagonal metric `FG = diag(-1, a², a², a²)`, `a = sa (x 0)`. All Christoffel symbols
of `FG` are written in closed form `Γ^i_{jk} = A_{ijk} a ȧ + B_{ijk} ȧ / a`, from which the Riemann
and Ricci tensors become a purely algebraic function of `(a, ȧ, ä)` (`Ric`), evaluated by brute
force: `R₀₀ = -3ä/a`, `Rᵢᵢ = aä + 2ȧ²`, off-diagonal `0`. For null `k`,
`Ric(k,k) = 2 (ȧ² - aä)/a² (k⁰)²`, and `ȧ² - aä > 0` for `a = (-t)^{2/3}`.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "IV" => 𝓘(ℝ, V)

/-! ## The identity chart of `FM` -/

theorem chartAt_target (p : FM) : (chartAt V p).target = dom := by
  ext x
  change x ∈ ((OpenPartialHomeomorph.refl V).subtypeRestr (s := FOpens) ⟨p⟩).target ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  simp [FOpens]

theorem chartAt_symm_val (p : FM) {x : V} (hx : x ∈ dom) :
    ((chartAt V p).symm x).1 = x := by
  have h := (OpenPartialHomeomorph.refl V).subtypeRestr_symm_apply
    (U := FOpens) ⟨p⟩ (y := x) (by rw [← chartAt_target p] at hx; exact hx)
  exact h

theorem chartAt_apply (p : FM) : chartAt V p p = p.1 := rfl

theorem coordinateLift_id (p : FM) {x : V} (hx : x ∈ dom) (v : V) :
    coordinateLift (chartAt V p) x v = v := by
  let q : FM := ⟨x, hx⟩
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, V)) (x := q)
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  have h2 : coordinateLift (chartAt V p) x =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) q).symm (extChartAt 𝓘(ℝ, V) q q) := by
    rfl
  rw [h2, h]
  rfl

/-- The derivative of the canonical chart at its base point is the identity. -/
theorem mfderiv_chartAt_id (p : FM) (v : TangentSpace IV p) :
    mfderiv IV IV (chartAt V p) p v = v := by
  have h := coordinateLift_chart_mfderiv (chartAt V p) (IsManifold.chart_mem_maximalAtlas p)
    (mem_chart_source V p) v
  exact (coordinateLift_id p (x := chartAt V p p) (by rw [chartAt_apply]; exact p.2) _).symm.trans h

/-- Abbreviation for the coordinate metric of `flrw` in the canonical chart at `p`. -/
abbrev chartG (p : FM) : MetricField 4 :=
  flrw.chart (chartAt V p) (IsManifold.chart_mem_maximalAtlas p)

/-- Coordinate matrix of `fG`. -/
def fGmat (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => fG x (Pi.single i 1) (Pi.single j 1)

theorem chartG_val (p : FM) {x : V} (hx : x ∈ dom) : (chartG p).val x = fGmat x := by
  ext i j
  have h := flrw.chart_inner (chartAt V p) (IsManifold.chart_mem_maximalAtlas p) x
    (Pi.single i 1) (Pi.single j 1)
  rw [coordinateLift_id p hx, coordinateLift_id p hx] at h
  change _ = fG ((chartAt V p).symm x).1 (Pi.single i 1) (Pi.single j 1) at h
  rw [chartAt_symm_val p hx] at h
  unfold MetricField.inner at h
  simp [Pi.single_apply] at h
  rw [h]
  rfl

/-! ## The Cartesian diagonal metric -/

/-- `ȧ`. -/
def sad (t : ℝ) : ℝ := -(2 / 3) * (-t) ^ (-(1 : ℝ) / 3)

/-- `ä`. -/
def sadd (t : ℝ) : ℝ := -(2 / 9) * (-t) ^ (-(4 : ℝ) / 3)

theorem hasDerivAt_sa {t : ℝ} (ht : t < 0) : HasDerivAt sa (sad t) t :=
  sa_hasDerivAt ht

theorem hasDerivAt_sad {t : ℝ} (ht : t < 0) : HasDerivAt sad (sadd t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have h2 := (h1.rpow_const (p := -(1 : ℝ) / 3) (Or.inl (by linarith))).const_mul (-(2 / 3 : ℝ))
  unfold sad sadd
  convert h2 using 1
  rw [show (-(1 : ℝ) / 3 - 1) = -(4 : ℝ) / 3 by norm_num]
  ring

/-- `g = diag(-1, a², a², a²)` on `dom`. -/
def FD : DiagonalMetric 4 where
  domain := dom
  isOpen_domain := isOpen_dom
  diag i x := if i = 0 then -1 else sa (x 0) ^ 2
  diag_ne_zero x hx i := by
    split_ifs
    · norm_num
    · exact pow_ne_zero 2 (sa_pos hx).ne'

abbrev FG : MetricField 4 := FD.toMetricField

theorem FG_val (x : V) : FG.val x = fGmat x := by
  ext i j
  rw [DiagonalMetric.toMetricField_val_apply]
  fin_cases i <;> fin_cases j <;> simp [FD, fGmat, fG_apply, Pi.single_apply]

theorem chartG_ricci (p : FM) {x : V} (hx : x ∈ dom) (μ ν : Fin 4) :
    (chartG p).ricci μ ν x = FG.ricci μ ν x :=
  MetricField.ricci_eq_of_eqOn isOpen_dom hx
    (fun _ hy => (chartG_val p hy).trans (FG_val _).symm) μ ν

/-! ## Christoffel symbols in closed form -/

theorem dg {x : V} (hx : x ∈ dom) (μ a b : Fin 4) :
    partialDeriv μ (fun y => FG.val y a b) x =
      if a = b ∧ a ≠ 0 ∧ μ = 0 then 2 * sa (x 0) * sad (x 0) else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [FD.partialDeriv_toMetricField_val_diag]
    by_cases ha : a = 0
    · subst ha
      have : FD.diag 0 = fun _ => -1 := by funext y; simp [FD]
      rw [this, partialDeriv_const]
      simp
    · have : FD.diag a = fun y => sa (y 0) ^ 2 := by funext y; simp [FD, ha]
      have hsq : HasDerivAt (fun t => sa t ^ 2) (2 * sa (x 0) * sad (x 0)) (x 0) := by
        have := (hasDerivAt_sa hx).pow 2
        convert this using 1
        simp
      rw [this, partialDeriv_comp_coord_of_hasDerivAt (φ := fun t => sa t ^ 2) μ 0 hsq]
      by_cases hμ : μ = 0
      · subst hμ; simp [ha]
      · simp [ha, hμ, Ne.symm hμ]
  · rw [FD.partialDeriv_toMetricField_val_offDiag μ hab]
    simp [hab]

def cA (i j k : Fin 4) : ℝ := if i = 0 ∧ j = k ∧ j ≠ 0 then 1 else 0

def cB (i j k : Fin 4) : ℝ := if i ≠ 0 ∧ ((j = 0 ∧ k = i) ∨ (k = 0 ∧ j = i)) then 1 else 0

/-- Closed-form Christoffel symbols. -/
def Γa (a b : ℝ) (i j k : Fin 4) : ℝ := cA i j k * (a * b) + cB i j k * (b / a)

/-- Their time derivatives. -/
def dΓa (a b c : ℝ) (i j k : Fin 4) : ℝ :=
  cA i j k * (b * b + a * c) + cB i j k * ((c * a - b * b) / a ^ 2)

theorem chr {x : V} (hx : x ∈ dom) (i j k : Fin 4) :
    FG.christoffel i j k x = Γa (sa (x 0)) (sad (x 0)) i j k := by
  rw [FD.christoffel_diag_eq_inv_mul_lower hx, MetricField.christoffelLower, dg hx, dg hx, dg hx]
  have ha := (sa_pos hx).ne'
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [FD, Γa, cA, cB] <;> field_simp

theorem dchr {x : V} (hx : x ∈ dom) (μ i j k : Fin 4) :
    partialDeriv μ (FG.christoffel i j k) x =
      if 0 = μ then dΓa (sa (x 0)) (sad (x 0)) (sadd (x 0)) i j k else 0 := by
  rw [partialDeriv_congr_on μ isOpen_dom hx (fun y hy => chr hy i j k)]
  have ha := (sa_pos hx).ne'
  have h : HasDerivAt (fun t => Γa (sa t) (sad t) i j k)
      (dΓa (sa (x 0)) (sad (x 0)) (sadd (x 0)) i j k) (x 0) := by
    exact (((hasDerivAt_sa hx).mul (hasDerivAt_sad hx)).const_mul (cA i j k)).add
      (((hasDerivAt_sad hx).div (hasDerivAt_sa hx) ha).const_mul (cB i j k))
  exact partialDeriv_comp_coord_of_hasDerivAt (φ := fun t => Γa (sa t) (sad t) i j k) μ 0 h

/-! ## Algebraic Riemann / Ricci -/

def Rm (a b c : ℝ) (ρ σ μ ν : Fin 4) : ℝ :=
  (if 0 = μ then dΓa a b c ρ ν σ else 0) - (if 0 = ν then dΓa a b c ρ μ σ else 0) +
    ∑ l : Fin 4, Γa a b ρ μ l * Γa a b l ν σ - ∑ l : Fin 4, Γa a b ρ ν l * Γa a b l μ σ

def Ric (a b c : ℝ) (σ ν : Fin 4) : ℝ := ∑ ρ : Fin 4, Rm a b c ρ σ ρ ν

theorem Ric_eq {a b c : ℝ} (ha : a ≠ 0) (σ ν : Fin 4) :
    Ric a b c σ ν = if σ = ν then (if σ = 0 then -3 * c / a else a * c + 2 * b ^ 2) else 0 := by
  fin_cases σ <;> fin_cases ν <;>
    simp [Ric, Rm, Γa, dΓa, cA, cB, Fin.sum_univ_four] <;> field_simp <;> ring

theorem FG_ricci {x : V} (hx : x ∈ dom) (σ ν : Fin 4) :
    FG.ricci σ ν x = Ric (sa (x 0)) (sad (x 0)) (sadd (x 0)) σ ν := by
  unfold MetricField.ricci MetricField.riemann Ric Rm
  simp only [dchr hx]
  simp only [chr hx]

/-! ## Null convergence -/

theorem contract_Ric {a b c : ℝ} (ha : a ≠ 0) (v : V) :
    MetricField.contract02 (fun σ ν (_ : V) => Ric a b c σ ν) 0 v v =
      -3 * c / a * v 0 ^ 2 + (a * c + 2 * b ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  unfold MetricField.contract02
  simp only [Ric_eq ha]
  simp [Fin.sum_univ_four]
  ring

theorem key_pos {t : ℝ} (ht : t < 0) : 0 < sad t ^ 2 - sa t * sadd t := by
  have h1 : 0 < (-t) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : 0 < (-t) ^ (-(4 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have h3 := sa_pos ht
  unfold sad sadd
  nlinarith [mul_pos h3 h2, mul_pos h1 h1]

/-- `Ric(k,k)` at `p` for any `k`, in terms of the components of `k`. -/
theorem ricciAt_eq (p : FM) (v : TangentSpace IV p) :
    flrw.ricciAt p v =
      -3 * sadd (p.1 0) / sa (p.1 0) * v 0 ^ 2 +
        (sa (p.1 0) * sadd (p.1 0) + 2 * sad (p.1 0) ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  have ha := (sa_pos' p).ne'
  show MetricField.contract02 (chartG p).ricci (chartAt V p p)
    (mfderiv IV IV (chartAt V p) p v) (mfderiv IV IV (chartAt V p) p v) = _
  rw [mfderiv_chartAt_id, chartAt_apply]
  unfold MetricField.contract02
  simp only [chartG_ricci p p.2, FG_ricci p.2, Ric_eq ha]
  simp [Fin.sum_univ_four]
  ring

/-- For a null `k`, `Ric(k,k) = 2 (ȧ² - aä)/a² (k⁰)²`. -/
theorem ricciAt_null (p : FM) (v : TangentSpace IV p) (hv : flrw.form p v v = 0) :
    flrw.ricciAt p v =
      2 * (sad (p.1 0) ^ 2 - sa (p.1 0) * sadd (p.1 0)) / sa (p.1 0) ^ 2 * v 0 ^ 2 := by
  have ha := (sa_pos' p).ne'
  have hv' : -(v 0 * v 0) + sa (p.1 0) ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) = 0 := by
    rw [← fG_apply p.1 v v]; exact hv
  have hS : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 / sa (p.1 0) ^ 2 := by
    field_simp
    linear_combination hv'
  rw [ricciAt_eq, hS]
  field_simp
  ring

theorem flrw_nullRicci : flrw.NullRicciConvergence := by
  intro p v hv
  rw [ricciAt_null p v hv]
  have := key_pos (mem_dom p)
  positivity

/-- Strict version: `Ric(k,k) > 0` for every nonzero null `k` (the witness is non-vacuum dust). -/
theorem flrw_nullRicci_pos (p : FM) (v : TangentSpace IV p) (hv0 : v ≠ 0)
    (hv : flrw.form p v v = 0) : 0 < flrw.ricciAt p v := by
  have ha := sa_pos' p
  have hv' : -(v 0 * v 0) + sa (p.1 0) ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) = 0 := by
    rw [← fG_apply p.1 v v]; exact hv
  rw [ricciAt_null p v hv]
  have hk := key_pos (mem_dom p)
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply hv0
    have hs : v 1 * v 1 + v 2 * v 2 + v 3 * v 3 = 0 := by
      rw [h0] at hv'
      have : sa (p.1 0) ^ 2 * (v 1 * v 1 + v 2 * v 2 + v 3 * v 3) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have : 0 < v 0 ^ 2 := by positivity
  positivity

end PseudoRiemannian.Penrose.FLRWWitness
