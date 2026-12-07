import PseudoRiemannian.Basic.Riemann

/-!
# Orthonormal coframes and dual frames

This file defines the flat metric signature `(s, +, …, +)` (with `s^2 = 1`, covering both
Lorentzian `s = -1` and Riemannian `s = +1`), orthonormal coframes (`OrthonormalCoframe`)
for a `MetricField (n + 1)`, and their pointwise inverse dual frames (`OrthonormalCoframe.frame`).

We prove:
* Basic algebraic identities for `sigDiag` and `etaMatrix`.
* Coframe/frame orthogonality (`coframe_mul_frame`, `frame_mul_coframe`) and componentwise forms.
* Inverse metric representation (`inv_metric_eq`): `g^{μν} = ∑ a, η_a E^μ_a E^ν_a`.
* Smoothness of the induced metric (`metric_isSmooth`) and dual frame (`contDiffOn_frame`).
* Partial derivative formula for the dual frame (`partialDeriv_frame`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- Diagonal signature vector `(s, 1, …, 1)` on `Fin (n + 1)`.
With `s = -1` this gives Lorentzian signature `(-, +, …, +)`; with `s = 1` it gives
Riemannian signature `(+, +, …, +)`. -/
def sigDiag (n : ℕ) (s : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases s (fun _ => 1)

/-- Diagonal flat metric matrix `η = diag(s, 1, …, 1)` of size `(n + 1) × (n + 1)`. -/
def etaMatrix (n : ℕ) (s : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (sigDiag n s)

/-- The temporal (`0`-th) entry of `sigDiag n s` is `s`. -/
@[simp]
theorem sigDiag_zero (n : ℕ) (s : ℝ) : sigDiag n s 0 = s := rfl

/-- Every spatial (`i.succ`) entry of `sigDiag n s` is `1`. -/
@[simp]
theorem sigDiag_succ (n : ℕ) (s : ℝ) (i : Fin n) : sigDiag n s i.succ = 1 := rfl

/-- Every entry of `sigDiag n s` squares to `1` when `s ^ 2 = 1`. -/
theorem sigDiag_sq {n : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (a : Fin (n + 1)) :
    (sigDiag n s a) ^ 2 = 1 := by
  refine Fin.cases ?_ ?_ a
  · simpa using hs
  · intro i; simp

/-- `sigDiag n s a * sigDiag n s a = 1` when `s ^ 2 = 1`. -/
theorem sigDiag_mul_self {n : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (a : Fin (n + 1)) :
    sigDiag n s a * sigDiag n s a = 1 := by
  have h := sigDiag_sq hs a
  rwa [sq] at h

/-- Every entry of `sigDiag n s` is nonzero when `s ^ 2 = 1`. -/
theorem sigDiag_ne_zero {n : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (a : Fin (n + 1)) :
    sigDiag n s a ≠ 0 := by
  intro h
  have hsq := sigDiag_sq hs a
  rw [h] at hsq
  norm_num at hsq

/-- `etaMatrix n s` is an involution (`η * η = 1`) when `s ^ 2 = 1`. -/
theorem etaMatrix_mul_etaMatrix {n : ℕ} {s : ℝ} (hs : s ^ 2 = 1) :
    etaMatrix n s * etaMatrix n s = 1 := by
  ext i j
  simp only [etaMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact sigDiag_mul_self hs i
  · rfl

/-- `etaMatrix n s` is symmetric. -/
theorem etaMatrix_isSymm (n : ℕ) (s : ℝ) : (etaMatrix n s).IsSymm := by
  ext i j
  simp only [etaMatrix, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- An orthonormal coframe (vielbein / tetrad) `e^a_μ(x)` for a `(n + 1)`-dimensional
pseudo-Riemannian metric `g` of signature `(s, +, …, +)` with `s ^ 2 = 1`. -/
structure OrthonormalCoframe (n : ℕ) (g : MetricField (n + 1)) (s : ℝ) where
  /-- Normalization `s ^ 2 = 1` (so `s = -1` Lorentzian or `s = +1` Riemannian). -/
  hs : s ^ 2 = 1
  /-- The coframe matrix `e^a_μ(x)` (row index `a` is the frame index, column `μ` is coordinate). -/
  coframe : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Invertibility of the coframe matrix on `g.domain`. -/
  det_ne_zero : ∀ x ∈ g.domain, (coframe x).det ≠ 0
  /-- Orthonormality relation `g_{μν}(x) = ∑ a, η_a e^a_μ(x) e^a_ν(x)` on `g.domain`. -/
  metric_eq : ∀ x ∈ g.domain, ∀ μ ν : Fin (n + 1),
    g.val x μ ν = ∑ a : Fin (n + 1), sigDiag n s a * coframe x a μ * coframe x a ν

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- The dual orthonormal frame `E^μ_a(x) = (e(x))⁻¹` (row index `μ` is coordinate,
column index `a` is the frame index). -/
noncomputable def frame (x : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (e.coframe x)⁻¹

/-- Entrywise `C^k` smoothness of the coframe on `g.domain`. -/
def IsSmooth (k : WithTop ℕ∞) : Prop :=
  ∀ a μ : Fin (n + 1), ContDiffOn ℝ k (fun x => e.coframe x a μ) g.domain

/-- Smoothness monotonicity: `C^k` implies `C^l` for `l ≤ k`. -/
theorem IsSmooth.of_le {e : OrthonormalCoframe n g s} {k l : WithTop ℕ∞}
    (h : e.IsSmooth k) (hle : l ≤ k) : e.IsSmooth l :=
  fun a μ => (h a μ).of_le hle

/-- Non-degeneracy of the coframe as `IsUnit (e.coframe x).det`. -/
theorem isUnit_det {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) : IsUnit (e.coframe x).det :=
  isUnit_iff_ne_zero.mpr (e.det_ne_zero x hx)

/-- Matrix identity `e(x) * E(x) = 1` on `g.domain`. -/
theorem coframe_mul_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    e.coframe x * e.frame x = 1 :=
  Matrix.mul_nonsing_inv (e.coframe x) (e.isUnit_det hx)

/-- Matrix identity `E(x) * e(x) = 1` on `g.domain`. -/
theorem frame_mul_coframe {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    e.frame x * e.coframe x = 1 :=
  Matrix.nonsing_inv_mul (e.coframe x) (e.isUnit_det hx)

/-- Componentwise identity `∑ ρ, e^a_ρ E^ρ_b = δ^a_b` on `g.domain`. -/
theorem sum_coframe_mul_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (a b : Fin (n + 1)) :
    ∑ ρ : Fin (n + 1), e.coframe x a ρ * e.frame x ρ b = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (e.coframe_mul_frame hx) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ a, E^μ_a e^a_ν = δ^μ_ν` on `g.domain`. -/
theorem sum_frame_mul_coframe {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (μ ν : Fin (n + 1)) :
    ∑ a : Fin (n + 1), e.frame x μ a * e.coframe x a ν = if μ = ν then 1 else 0 := by
  have h := congrFun (congrFun (e.frame_mul_coframe hx) μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Matrix form of the metric relation: `g(x) = e(x)ᵀ * η * e(x)` on `g.domain`. -/
theorem metric_matrix_eq {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    g.val x = (e.coframe x)ᵀ * etaMatrix n s * e.coframe x := by
  ext μ ν
  rw [e.metric_eq x hx μ ν]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  have : ∑ b : Fin (n + 1), e.coframe x b μ * (if b = a then sigDiag n s b else 0) * e.coframe x a ν =
      e.coframe x a μ * sigDiag n s a * e.coframe x a ν := by
    simp
  rw [this]
  ring

/-- Matrix form of the inverse metric relation: `g⁻¹(x) = E(x) * η * E(x)ᵀ` on `g.domain`. -/
theorem inv_metric_matrix_eq {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) :
    g.inv x = e.frame x * etaMatrix n s * (e.frame x)ᵀ := by
  have hmul : (e.frame x * etaMatrix n s * (e.frame x)ᵀ) * g.val x = 1 := by
    rw [e.metric_matrix_eq hx]
    have htr : (e.frame x)ᵀ * (e.coframe x)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, e.coframe_mul_frame hx, Matrix.transpose_one]
    calc
      (e.frame x * etaMatrix n s * (e.frame x)ᵀ) * ((e.coframe x)ᵀ * etaMatrix n s * e.coframe x)
        = e.frame x * etaMatrix n s * ((e.frame x)ᵀ * (e.coframe x)ᵀ) * etaMatrix n s * e.coframe x := by
          simp only [Matrix.mul_assoc]
      _ = e.frame x * (etaMatrix n s * etaMatrix n s) * e.coframe x := by
          rw [htr, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = e.frame x * e.coframe x := by
          rw [etaMatrix_mul_etaMatrix e.hs, Matrix.mul_one]
      _ = 1 := e.frame_mul_coframe hx
  calc
    g.inv x = 1 * g.inv x := (Matrix.one_mul _).symm
    _ = ((e.frame x * etaMatrix n s * (e.frame x)ᵀ) * g.val x) * g.inv x := by rw [hmul]
    _ = (e.frame x * etaMatrix n s * (e.frame x)ᵀ) * (g.val x * g.inv x) := by
        simp only [Matrix.mul_assoc]
    _ = e.frame x * etaMatrix n s * (e.frame x)ᵀ := by rw [g.mul_inv hx, Matrix.mul_one]

/-- Componentwise inverse metric identity:
`g^{μν}(x) = ∑ a, sigDiag n s a * E^μ_a(x) * E^ν_a(x)` on `g.domain`. -/
theorem inv_metric_eq {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (μ ν : Fin (n + 1)) :
    g.inv x μ ν = ∑ a : Fin (n + 1), sigDiag n s a * e.frame x μ a * e.frame x ν a := by
  have h := congrFun (congrFun (e.inv_metric_matrix_eq hx) μ) ν
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, etaMatrix, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  have : ∑ b : Fin (n + 1), e.frame x μ b * (if b = a then sigDiag n s b else 0) * e.frame x ν a =
      e.frame x μ a * sigDiag n s a * e.frame x ν a := by
    simp
  rw [this]
  ring

/-- Contracting the metric with a frame vector lowers the frame index via `η`:
`∑ σ, g_{ρσ} E^σ_a = sigDiag n s a * e^a_ρ`. -/
theorem sum_val_mul_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (ρ a : Fin (n + 1)) :
    ∑ σ : Fin (n + 1), g.val x ρ σ * e.frame x σ a = sigDiag n s a * e.coframe x a ρ := by
  calc
    ∑ σ : Fin (n + 1), g.val x ρ σ * e.frame x σ a
      = ∑ σ : Fin (n + 1), (∑ c : Fin (n + 1), sigDiag n s c * e.coframe x c ρ * e.coframe x c σ) *
          e.frame x σ a := by
        refine Finset.sum_congr rfl fun σ _ => by rw [e.metric_eq x hx ρ σ]
    _ = ∑ c : Fin (n + 1), (sigDiag n s c * e.coframe x c ρ) *
          ∑ σ : Fin (n + 1), e.coframe x c σ * e.frame x σ a := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ c : Fin (n + 1), (sigDiag n s c * e.coframe x c ρ) * (if c = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun c _ => by rw [e.sum_coframe_mul_frame hx c a]
    _ = sigDiag n s a * e.coframe x a ρ := by simp

/-- Orthonormality of the dual frame vectors:
`∑ ρ, ∑ σ, g_{ρσ} E^ρ_a E^σ_b = if a = b then sigDiag n s a else 0`. -/
theorem sum_val_mul_frame_mul_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (a b : Fin (n + 1)) :
    ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1), g.val x ρ σ * e.frame x ρ a * e.frame x σ b =
      if a = b then sigDiag n s a else 0 := by
  calc
    ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1), g.val x ρ σ * e.frame x ρ a * e.frame x σ b
      = ∑ ρ : Fin (n + 1), (∑ σ : Fin (n + 1), g.val x ρ σ * e.frame x σ b) * e.frame x ρ a := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ ρ : Fin (n + 1), sigDiag n s b * (e.coframe x b ρ * e.frame x ρ a) := by
        refine Finset.sum_congr rfl fun ρ _ => by
          rw [e.sum_val_mul_frame hx ρ b]; ring
    _ = sigDiag n s b * ∑ ρ : Fin (n + 1), e.coframe x b ρ * e.frame x ρ a := by
        rw [← Finset.mul_sum]
    _ = sigDiag n s b * (if b = a then 1 else 0) := by
        rw [e.sum_coframe_mul_frame hx b a]
    _ = if a = b then sigDiag n s a else 0 := by
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp [h, h']

/-- If the orthonormal coframe is `C^k` on `g.domain`, then the metric `g` is `C^k` on `g.domain`. -/
theorem metric_isSmooth {k : WithTop ℕ∞} (he : e.IsSmooth k) : g.IsSmooth k := by
  intro μ ν
  refine ContDiffOn.congr (f := fun x =>
      ∑ a : Fin (n + 1), sigDiag n s a * e.coframe x a μ * e.coframe x a ν) ?_ ?_
  · exact ContDiffOn.sum fun a _ =>
      (contDiffOn_const.mul (he a μ)).mul (he a ν)
  · intro x hx
    exact e.metric_eq x hx μ ν

/-- If the coframe is `C^k` on `g.domain`, then its determinant is `C^k` on `g.domain`. -/
theorem contDiffOn_det {k : WithTop ℕ∞} (he : e.IsSmooth k) :
    ContDiffOn ℝ k (fun x => (e.coframe x).det) g.domain :=
  MetricField.contDiffOn_det_of_entries he

/-- If the coframe is `C^k` on `g.domain`, then every entry of its adjugate is `C^k`
on `g.domain`. -/
theorem contDiffOn_adjugate {k : WithTop ℕ∞} (he : e.IsSmooth k) (μ a : Fin (n + 1)) :
    ContDiffOn ℝ k (fun x => (e.coframe x).adjugate μ a) g.domain := by
  have hadj : (fun x => (e.coframe x).adjugate μ a) =
      fun x => (Matrix.updateRow (e.coframe x) a
        (Pi.single (M := fun _ : Fin (n + 1) => ℝ) μ 1)).det := by
    ext x
    simp [Matrix.adjugate_apply]
  rw [hadj]
  refine MetricField.contDiffOn_det_of_entries fun i j => ?_
  by_cases hi : i = a
  · subst hi
    have heq : (fun x => Matrix.updateRow (e.coframe x) i
        (Pi.single (M := fun _ : Fin (n + 1) => ℝ) μ 1) i j) =
        (fun _ => Pi.single (M := fun _ : Fin (n + 1) => ℝ) μ 1 j) := by
      ext x; simp [Matrix.updateRow_self]
    rw [heq]
    exact contDiffOn_const
  · simpa [Matrix.updateRow_ne hi] using he i j

/-- If the coframe is `C^k` on `g.domain`, then every entry of the dual frame `E^μ_a` is `C^k`
on `g.domain`. -/
theorem contDiffOn_frame {k : WithTop ℕ∞} (he : e.IsSmooth k) (μ a : Fin (n + 1)) :
    ContDiffOn ℝ k (fun x => e.frame x μ a) g.domain := by
  have hinv : (fun x => e.frame x μ a) =
      fun x => (e.coframe x).det⁻¹ * (e.coframe x).adjugate μ a := by
    ext x
    simp [frame, Matrix.inv_def, smul_eq_mul]
  rw [hinv]
  exact ((e.contDiffOn_det he).inv (fun x hx => e.det_ne_zero x hx)).mul
    (e.contDiffOn_adjugate he μ a)

/-- Coframe entries are differentiable at every point of `g.domain` when `e` is `C^1`. -/
theorem differentiableAt_coframe {k : WithTop ℕ∞} {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (hk : 1 ≤ k) (he : e.IsSmooth k) (a μ : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y => e.coframe y a μ) x :=
  differentiableAt_of_contDiffOn g.isOpen_domain hx hk (he a μ)

/-- Dual frame entries are differentiable at every point of `g.domain` when `e` is `C^1`. -/
theorem differentiableAt_frame {k : WithTop ℕ∞} {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (hk : 1 ≤ k) (he : e.IsSmooth k) (μ a : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y => e.frame y μ a) x :=
  differentiableAt_of_contDiffOn g.isOpen_domain hx hk (e.contDiffOn_frame he μ a)

/-- Partial derivative of the dual frame:
`∂_μ E^ρ_b = - ∑ c, ∑ σ, E^ρ_c (∂_μ e^c_σ) E^σ_b`. -/
theorem partialDeriv_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (μ ρ b : Fin (n + 1)) :
    partialDeriv μ (fun y => e.frame y ρ b) x =
      - ∑ c : Fin (n + 1), ∑ σ : Fin (n + 1),
          e.frame x ρ c * partialDeriv μ (fun y => e.coframe y c σ) x * e.frame x σ b := by
  have hprod : ∀ c : Fin (n + 1),
      ∑ σ : Fin (n + 1), (partialDeriv μ (fun y => e.coframe y c σ) x * e.frame x σ b +
        e.coframe x c σ * partialDeriv μ (fun y => e.frame y σ b) x) = 0 := by
    intro c
    have h0 : partialDeriv μ (fun y => ∑ σ : Fin (n + 1), e.coframe y c σ * e.frame y σ b) x = 0 := by
      rw [partialDeriv_congr_on μ g.isOpen_domain hx
        (fun y hy => e.sum_coframe_mul_frame hy c b)]
      exact partialDeriv_const μ _ x
    rw [partialDeriv_sum Finset.univ μ (fun σ _ =>
      (e.differentiableAt_coframe hx le_rfl he c σ).fun_mul
        (e.differentiableAt_frame hx le_rfl he σ b))] at h0
    simpa [partialDeriv_mul μ (e.differentiableAt_coframe hx le_rfl he c _)
      (e.differentiableAt_frame hx le_rfl he _ b)] using h0
  have hsum : ∑ c : Fin (n + 1), e.frame x ρ c *
      (∑ σ : Fin (n + 1), (partialDeriv μ (fun y => e.coframe y c σ) x * e.frame x σ b +
        e.coframe x c σ * partialDeriv μ (fun y => e.frame y σ b) x)) = 0 := by
    simp [hprod]
  have hsplit : ∑ c : Fin (n + 1), e.frame x ρ c *
      (∑ σ : Fin (n + 1), (partialDeriv μ (fun y => e.coframe y c σ) x * e.frame x σ b +
        e.coframe x c σ * partialDeriv μ (fun y => e.frame y σ b) x)) =
      (∑ c : Fin (n + 1), ∑ σ : Fin (n + 1),
        e.frame x ρ c * partialDeriv μ (fun y => e.coframe y c σ) x * e.frame x σ b) +
      partialDeriv μ (fun y => e.frame y ρ b) x := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun σ _ => by ring
    · rw [Finset.sum_comm]
      calc
        ∑ σ : Fin (n + 1), ∑ c : Fin (n + 1),
            e.frame x ρ c * (e.coframe x c σ * partialDeriv μ (fun y => e.frame y σ b) x)
          = ∑ σ : Fin (n + 1), (∑ c : Fin (n + 1), e.frame x ρ c * e.coframe x c σ) *
              partialDeriv μ (fun y => e.frame y σ b) x := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ σ : Fin (n + 1), (if ρ = σ then (1 : ℝ) else 0) *
              partialDeriv μ (fun y => e.frame y σ b) x := by
            refine Finset.sum_congr rfl fun σ _ => by rw [e.sum_frame_mul_coframe hx ρ σ]
        _ = partialDeriv μ (fun y => e.frame y ρ b) x := by simp
  linarith

end OrthonormalCoframe

end PseudoRiemannian
