import PseudoRiemannian.Matter.EnergyConditions.Basic
import PseudoRiemannian.Frame.Coframe

/-!
# Causal Structure and Time-Orientation in a Lorentzian Chart

This file extends the pointwise causal predicates `MetricField.IsTimelike`, `MetricField.IsNull`,
and `MetricField.IsCausal` from `EnergyConditions/Basic.lean` with spacelike classification,
causal trichotomy, and time-orientation induced by a Lorentzian orthonormal coframe
`e : OrthonormalCoframe m g (-1)`:

* `MetricField.IsSpacelike`, `MetricField.causal_trichotomy`,
  `MetricField.isCausal_iff_timelike_or_null`.
* `OrthonormalCoframe.IsFutureDirected`, `OrthonormalCoframe.frame_zero_isFutureDirected`,
  `OrthonormalCoframe.frame_zero_isTimelike`, `OrthonormalCoframe.isFutureDirected_iff_inner_frame_zero_neg`.
* `OrthonormalCoframe.futureCausal_inner_nonpos`: `g_x(v, w) ≤ 0` for future-directed causal
  vectors `v, w`.
* `OrthonormalCoframe.futureCausal_add_isCausal` and
  `OrthonormalCoframe.futureTimelike_add_futureCausal_isTimelike`: closure of the future-directed
  causal and timelike cones under addition.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- A tangent vector `v` at `x` is spacelike (`g_x(v, v) > 0` in mostly-plus signature). -/
def IsSpacelike (x : Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  0 < g.inner x v v

/-- The metric inner product of the zero vector with itself vanishes. -/
@[simp]
theorem inner_zero_self (x : Fin n → ℝ) : g.inner x 0 0 = 0 := by
  unfold inner
  simp

/-- Every timelike vector is nonzero. -/
theorem IsTimelike.ne_zero {g : MetricField n} {x v : Fin n → ℝ} (hv : g.IsTimelike x v) :
    v ≠ 0 := by
  intro h0
  unfold IsTimelike at hv
  rw [h0, g.inner_zero_self] at hv
  exact lt_irrefl 0 hv

/-- Every spacelike vector is nonzero. -/
theorem IsSpacelike.ne_zero {g : MetricField n} {x v : Fin n → ℝ} (hv : g.IsSpacelike x v) :
    v ≠ 0 := by
  intro h0
  unfold IsSpacelike at hv
  rw [h0, g.inner_zero_self] at hv
  exact lt_irrefl 0 hv

/-- A tangent vector is causal if and only if it is timelike or null. -/
theorem isCausal_iff_timelike_or_null (x v : Fin n → ℝ) :
    g.IsCausal x v ↔ g.IsTimelike x v ∨ g.IsNull x v :=
  le_iff_lt_or_eq

/-- **Causal trichotomy**: every tangent vector is timelike, null, or spacelike. -/
theorem causal_trichotomy (x v : Fin n → ℝ) :
    g.IsTimelike x v ∨ g.IsNull x v ∨ g.IsSpacelike x v :=
  lt_trichotomy (g.inner x v v) 0

/-- Nonzero scalar multiplication preserves timelike vectors. -/
theorem IsTimelike.smul {g : MetricField n} {x v : Fin n → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hv : g.IsTimelike x v) : g.IsTimelike x (fun μ => c * v μ) := by
  unfold IsTimelike at hv ⊢
  rw [g.inner_smul_left, g.inner_smul_right]
  have hsq : 0 < c * c := mul_self_pos.mpr hc
  nlinarith

/-- Scalar multiplication preserves null vectors. -/
theorem IsNull.smul {g : MetricField n} {x v : Fin n → ℝ} (c : ℝ) (hv : g.IsNull x v) :
    g.IsNull x (fun μ => c * v μ) := by
  unfold IsNull at hv ⊢
  rw [g.inner_smul_left, g.inner_smul_right, hv, mul_zero, mul_zero]

/-- Scalar multiplication preserves causal vectors. -/
theorem IsCausal.smul {g : MetricField n} {x v : Fin n → ℝ} (c : ℝ) (hv : g.IsCausal x v) :
    g.IsCausal x (fun μ => c * v μ) := by
  unfold IsCausal at hv ⊢
  rw [g.inner_smul_left, g.inner_smul_right]
  have hsq : 0 ≤ c * c := mul_self_nonneg c
  nlinarith

end MetricField

namespace OrthonormalCoframe

variable {m : ℕ} {g : MetricField (m + 1)}

/-- Time-orientation induced by a Lorentzian orthonormal coframe `e : OrthonormalCoframe m g (-1)`:
a vector `v` at `x` is future-directed if its temporal coframe component
`e^0_μ(x) v^μ = -g_x(E_0(x), v)` is strictly positive. -/
def IsFutureDirected (e : OrthonormalCoframe m g (-1)) (x : Fin (m + 1) → ℝ)
    (v : Fin (m + 1) → ℝ) : Prop :=
  0 < ∑ μ : Fin (m + 1), e.coframe x 0 μ * v μ

/-- Inner product with the timelike frame vector `E_0` equals minus the `0`-th coframe component:
`g_x(E_0(x), v) = -∑ μ, e^0_μ(x) v^μ`. -/
theorem inner_frame_zero (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ g.domain) (v : Fin (m + 1) → ℝ) :
    g.inner x (fun μ => e.frame x μ 0) v = -∑ μ : Fin (m + 1), e.coframe x 0 μ * v μ := by
  rw [e.inner_eq_frame hx]
  have h0 : ∑ μ : Fin (m + 1), e.coframe x 0 μ * e.frame x μ 0 = 1 := by
    simpa using e.sum_coframe_mul_frame hx 0 0
  have hi : ∀ i : Fin m, ∑ μ : Fin (m + 1), e.coframe x i.succ μ * e.frame x μ 0 = 0 := by
    intro i
    have hne : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
    simpa [hne] using e.sum_coframe_mul_frame hx i.succ 0
  rw [h0]
  simp only [hi, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul]

/-- A vector `v` is future-directed relative to `e` if and only if `g_x(E_0(x), v) < 0`. -/
theorem isFutureDirected_iff_inner_frame_zero_neg (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) (v : Fin (m + 1) → ℝ) :
    e.IsFutureDirected x v ↔ g.inner x (fun μ => e.frame x μ 0) v < 0 := by
  rw [e.inner_frame_zero hx v]
  unfold IsFutureDirected
  constructor <;> intro h <;> linarith

/-- The timelike frame vector `E_0(x)` is future-directed. -/
theorem frame_zero_isFutureDirected (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) :
    e.IsFutureDirected x (fun μ => e.frame x μ 0) := by
  unfold IsFutureDirected
  have h := e.sum_coframe_mul_frame hx 0 0
  simp only [↓reduceIte] at h
  linarith

/-- The timelike frame vector `E_0(x)` is timelike (`g_x(E_0, E_0) = -1 < 0`). -/
theorem frame_zero_isTimelike (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) :
    g.IsTimelike x (fun μ => e.frame x μ 0) := by
  unfold MetricField.IsTimelike
  rw [e.inner_frame_zero hx]
  have h := e.sum_coframe_mul_frame hx 0 0
  simp only [↓reduceIte] at h
  linarith

/-- Every future-directed vector is nonzero. -/
theorem IsFutureDirected.ne_zero {e : OrthonormalCoframe m g (-1)} {x v : Fin (m + 1) → ℝ}
    (hv : e.IsFutureDirected x v) : v ≠ 0 := by
  intro h0
  unfold IsFutureDirected at hv
  simp [h0] at hv

/-- Positive scalar multiplication preserves future-directedness. -/
theorem IsFutureDirected.smul {e : OrthonormalCoframe m g (-1)} {x v : Fin (m + 1) → ℝ} {c : ℝ}
    (hc : 0 < c) (hv : e.IsFutureDirected x v) :
    e.IsFutureDirected x (fun μ => c * v μ) := by
  unfold IsFutureDirected at hv ⊢
  have hpull : ∑ μ : Fin (m + 1), e.coframe x 0 μ * (c * v μ) =
      c * ∑ μ : Fin (m + 1), e.coframe x 0 μ * v μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [hpull]
  exact mul_pos hc hv

/-- Addition preserves future-directedness. -/
theorem IsFutureDirected.add {e : OrthonormalCoframe m g (-1)} {x v w : Fin (m + 1) → ℝ}
    (hv : e.IsFutureDirected x v) (hw : e.IsFutureDirected x w) :
    e.IsFutureDirected x (fun μ => v μ + w μ) := by
  unfold IsFutureDirected at hv hw ⊢
  have hsplit : ∑ μ : Fin (m + 1), e.coframe x 0 μ * (v μ + w μ) =
      (∑ μ : Fin (m + 1), e.coframe x 0 μ * v μ) +
      (∑ μ : Fin (m + 1), e.coframe x 0 μ * w μ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  exact add_pos hv hw

private theorem neg_mul_add_le_zero_of_sq_le {a b su sv p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsv0 : 0 ≤ sv)
    (hsu : su ≤ a ^ 2) (hsv : sv ≤ b ^ 2) (hp : p ^ 2 ≤ su * sv) :
    -a * b + p ≤ 0 := by
  have hprod : su * sv ≤ a ^ 2 * b ^ 2 := mul_le_mul hsu hsv hsv0 (sq_nonneg a)
  have hp2 : p ^ 2 ≤ (a * b) ^ 2 := by nlinarith
  have hab : 0 < a * b := mul_pos ha hb
  nlinarith

private theorem fin_cauchy_schwarz {m : ℕ} (a b : Fin m → ℝ) :
    (∑ i : Fin m, a i * b i) ^ 2 ≤ (∑ i : Fin m, (a i) ^ 2) * (∑ i : Fin m, (b i) ^ 2) := by
  have hlag : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      ∑ i : Fin m, ∑ j : Fin m, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i : Fin m, (a i) ^ 2) * (∑ i : Fin m, (b i) ^ 2) -
          (∑ i : Fin m, a i * b i) ^ 2) := by
    have hterm : ∀ i j : Fin m,
        (a i * b j - a j * b i) ^ 2 =
          (a i) ^ 2 * (b j) ^ 2 - 2 * ((a i * b i) * (a j * b j)) + (a j) ^ 2 * (b i) ^ 2 :=
      fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (a i) ^ 2 * (b j) ^ 2 =
        (∑ i : Fin m, (a i) ^ 2) * (∑ j : Fin m, (b j) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((a i * b i) * (a j * b j)) =
        2 * (∑ i : Fin m, a i * b i) ^ 2 := by
      rw [sq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ i : Fin m, ∑ j : Fin m, (a j) ^ 2 * (b i) ^ 2 =
        (∑ i : Fin m, (a i) ^ 2) * (∑ j : Fin m, (b j) ^ 2) := by
      rw [Finset.sum_comm]; exact h1
    rw [h1, h2, h3]; ring
  linarith

/-- **Inner product of two future-directed causal vectors is nonpositive**:
if `v, w` are causal and future-directed relative to a Lorentzian orthonormal coframe `e`, then
`g_x(v, w) ≤ 0`. -/
theorem futureCausal_inner_nonpos (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ g.domain) {v w : Fin (m + 1) → ℝ}
    (hv : g.IsCausal x v) (hw : g.IsCausal x w)
    (hvf : e.IsFutureDirected x v) (hwf : e.IsFutureDirected x w) :
    g.inner x v w ≤ 0 := by
  obtain ⟨V, hV⟩ : ∃ V : Fin (m + 1) → ℝ,
      ∀ a, V a = ∑ μ : Fin (m + 1), e.coframe x a μ * v μ := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (m + 1) → ℝ,
      ∀ a, W a = ∑ ν : Fin (m + 1), e.coframe x a ν * w ν := ⟨_, fun _ => rfl⟩
  have hV0 : 0 < V 0 := by rw [hV 0]; exact hvf
  have hW0 : 0 < W 0 := by rw [hW 0]; exact hwf
  have hvv_eq : g.inner x v v = -(V 0) ^ 2 + ∑ i : Fin m, (V i.succ) ^ 2 := by
    rw [e.inner_eq_frame hx v v]
    simp_rw [← hV, sq, neg_mul]
  have hww_eq : g.inner x w w = -(W 0) ^ 2 + ∑ i : Fin m, (W i.succ) ^ 2 := by
    rw [e.inner_eq_frame hx w w]
    simp_rw [← hW, sq, neg_mul]
  have hvv : ∑ i : Fin m, (V i.succ) ^ 2 ≤ (V 0) ^ 2 := by
    unfold MetricField.IsCausal at hv
    linarith only [hvv_eq, hv]
  have hww : ∑ i : Fin m, (W i.succ) ^ 2 ≤ (W 0) ^ 2 := by
    unfold MetricField.IsCausal at hw
    linarith only [hww_eq, hw]
  have hcs := fin_cauchy_schwarz (fun i : Fin m => V i.succ) (fun i : Fin m => W i.succ)
  rw [e.inner_eq_frame hx v w]
  simp_rw [← hV, ← hW]
  exact neg_mul_add_le_zero_of_sq_le hV0 hW0
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
    hvv hww hcs

/-- **Closure of the future-directed causal cone under addition**: the sum of two future-directed
causal vectors is a future-directed (hence nonzero) causal vector. -/
theorem futureCausal_add_isCausal (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ g.domain) {v w : Fin (m + 1) → ℝ}
    (hv : g.IsCausal x v) (hw : g.IsCausal x w)
    (hvf : e.IsFutureDirected x v) (hwf : e.IsFutureDirected x w) :
    g.IsCausal x (fun μ => v μ + w μ) ∧ e.IsFutureDirected x (fun μ => v μ + w μ) := by
  refine ⟨?_, hvf.add hwf⟩
  unfold MetricField.IsCausal at hv hw ⊢
  rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, g.inner_symm hx w v]
  have hvw := e.futureCausal_inner_nonpos hx hv hw hvf hwf
  linarith

/-- The sum of a future-directed timelike vector and a future-directed causal vector is
future-directed timelike. -/
theorem futureTimelike_add_futureCausal_isTimelike (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) {v w : Fin (m + 1) → ℝ}
    (hv : g.IsTimelike x v) (hw : g.IsCausal x w)
    (hvf : e.IsFutureDirected x v) (hwf : e.IsFutureDirected x w) :
    g.IsTimelike x (fun μ => v μ + w μ) ∧ e.IsFutureDirected x (fun μ => v μ + w μ) := by
  have hvc : g.IsCausal x v := hv.isCausal
  refine ⟨?_, hvf.add hwf⟩
  unfold MetricField.IsTimelike at hv ⊢
  unfold MetricField.IsCausal at hw
  rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, g.inner_symm hx w v]
  have hvw := e.futureCausal_inner_nonpos hx hvc hw hvf hwf
  linarith

end OrthonormalCoframe

end PseudoRiemannian
