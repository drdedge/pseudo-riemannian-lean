import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianAlgebra

/-!
# Theorem 1: 4D Pfaffian density equals `det(e) * 𝒢`

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace OrthonormalCoframe

private noncomputable def frameRiemann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (a b p q : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    e.frame x α a * e.frame x β b * e.frame x μ p * e.frame x ν q *
      g.riemannLower α β μ ν x

private theorem curvForm_eq_sum_frameRiemann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ ν : Fin 4) :
    sigDiag 3 s b * e.curvForm a b μ ν x =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
          e.coframe x p μ * e.coframe x q ν := by
  have hlow : sigDiag 3 s b * e.curvForm a b μ ν x =
      sigDiag 3 s a * sigDiag 3 s b * e.curvFormLower a b μ ν x := by
    unfold curvFormLower
    have hsq := sigDiag_mul_self e.hs a
    calc
      sigDiag 3 s b * e.curvForm a b μ ν x
        = (sigDiag 3 s a * sigDiag 3 s a) * (sigDiag 3 s b * e.curvForm a b μ ν x) := by
          rw [hsq, one_mul]
      _ = sigDiag 3 s a * sigDiag 3 s b * (sigDiag 3 s a * e.curvForm a b μ ν x) := by ring
  rw [hlow, e.curvFormLower_eq_riemannLower hx he a b μ ν]
  have hrecon :
      ∑ p : Fin 4, ∑ q : Fin 4, e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν =
      ∑ α : Fin 4, ∑ β : Fin 4, e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
    unfold frameRiemann
    simp_rw [Finset.sum_mul]
    calc
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
            g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν
        = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x *
              (∑ p : Fin 4, e.frame x γ p * e.coframe x p μ) *
              (∑ q : Fin 4, e.frame x δ q * e.coframe x q ν) := by
          have hswap_q : ∀ p : Fin 4,
              ∑ q : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
                  g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν =
              ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ q : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x γ p * e.frame x δ q *
                  g.riemannLower α β γ δ x * e.coframe x p μ * e.coframe x q ν :=
            fun p => (sum_comm_4_1 _).symm
          simp_rw [hswap_q]
          rw [(sum_comm_4_1 _).symm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
          rw [show (e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x) *
                (∑ p : Fin 4, e.frame x γ p * e.coframe x p μ) =
                ∑ p : Fin 4, (e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x) *
                  (e.frame x γ p * e.coframe x p μ) from Finset.mul_sum ..,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            e.frame x α a * e.frame x β b * g.riemannLower α β γ δ x *
              (if γ = μ then (1 : ℝ) else 0) * (if δ = ν then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by
              rw [e.sum_frame_mul_coframe hx γ μ, e.sum_frame_mul_coframe hx δ ν]
      _ = ∑ α : Fin 4, ∑ β : Fin 4, e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
          simp
  rw [← hrecon, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

private theorem frameRiemann_ricci {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (b d : Fin 4) :
    ∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a d =
      ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν d * g.ricci σ ν x := by
  unfold frameRiemann
  simp_rw [Finset.mul_sum]
  calc
    ∑ a : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
          g.riemannLower α β μ ν x)
      = ∑ β : Fin 4, ∑ ν : Fin 4, e.frame x β b * e.frame x ν d *
          ∑ μ : Fin 4, ∑ α : Fin 4,
            (∑ a : Fin 4, sigDiag 3 s a * e.frame x μ a * e.frame x α a) *
              g.riemannLower α β μ ν x := by
        rw [(sum_comm_4_1 (fun α β μ ν a =>
          sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
            g.riemannLower α β μ ν x))).symm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        trans (∑ α : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ a : Fin 4,
          sigDiag 3 s a * (e.frame x α a * e.frame x β b * e.frame x μ a * e.frame x ν d *
            g.riemannLower α β μ ν x))
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ β : Fin 4, ∑ ν : Fin 4, e.frame x β b * e.frame x ν d *
          ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α * g.riemannLower α β μ ν x := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
        refine congrArg ((e.frame x β b * e.frame x ν d) * ·) ?_
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by
          rw [← e.inv_metric_eq hx μ α]
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν d * g.ricci σ ν x := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
        refine congrArg ((e.frame x σ b * e.frame x ν d) * ·) ?_
        unfold MetricField.ricci
        refine Finset.sum_congr rfl fun μ _ => g.sum_inv_mul_riemannLower hx μ σ μ ν

private theorem frameRiemann_kretschmann {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
        e.frameRiemann x a b c d * e.frameRiemann x a b c d = g.kretschmann x := by
  unfold MetricField.kretschmann MetricField.riemannUpper frameRiemann
  simp_rw [e.inv_metric_eq hx]
  symm
  calc
    ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
          (∑ a : Fin 4, sigDiag 3 s a * e.frame x α a * e.frame x α' a) *
          (∑ b : Fin 4, sigDiag 3 s b * e.frame x β b * e.frame x β' b) *
          (∑ c : Fin 4, sigDiag 3 s c * e.frame x μ c * e.frame x μ' c) *
          (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x ν' d) *
          g.riemannLower α' β' μ' ν' x) *
        g.riemannLower α β μ ν x
      = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
              (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
                e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        have hpull : ∀ α' β' μ' ν' : Fin 4,
            (∑ a : Fin 4, sigDiag 3 s a * e.frame x α a * e.frame x α' a) *
            (∑ b : Fin 4, sigDiag 3 s b * e.frame x β b * e.frame x β' b) *
            (∑ c : Fin 4, sigDiag 3 s c * e.frame x μ c * e.frame x μ' c) *
            (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x ν' d) *
            g.riemannLower α' β' μ' ν' x * g.riemannLower α β μ ν x =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) *
                (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x) := by
          intro α' β' μ' ν'
          have h4 : ∀ (f1 f2 f3 f4 : Fin 4 → ℝ) (c : ℝ),
              (∑ a, f1 a) * (∑ b, f2 b) * (∑ p, f3 p) * (∑ q, f4 q) * c =
              ∑ a, ∑ b, ∑ p, ∑ q, f1 a * f2 b * f3 p * f4 q * c := by
            intro f1 f2 f3 f4 c
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show f1 a * ∑ b, f2 b = ∑ b, f1 a * f2 b from Finset.mul_sum ..,
                Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [show f1 a * f2 b * ∑ p, f3 p = ∑ p, f1 a * f2 b * f3 p from Finset.mul_sum ..,
                Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [show f1 a * f2 b * f3 p * ∑ q, f4 q = ∑ q, f1 a * f2 b * f3 p * f4 q from Finset.mul_sum ..,
                Finset.sum_mul]
          rw [mul_assoc _ (g.riemannLower α' β' μ' ν' x) (g.riemannLower α β μ ν x), h4]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        trans (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) *
                (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                  g.riemannLower α' β' μ' ν' x))
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν' _ => hpull α' β' μ' ν'
        · rw [sum_comm_4_4 (fun α' β' μ' ν' a b c d =>
            sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
              (e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x))]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                g.riemannLower α β μ ν x) *
            (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x) := by
        rw [sum_comm_4_4 (fun α β μ ν a b c d =>
          sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
            (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
              g.riemannLower α β μ ν x) *
            (∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              e.frame x α' a * e.frame x β' b * e.frame x μ' c * e.frame x ν' d *
                g.riemannLower α' β' μ' ν' x))]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [show sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                  g.riemannLower α β μ ν x) =
              ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                sigDiag 3 s a * sigDiag 3 s b * sigDiag 3 s c * sigDiag 3 s d *
                  (e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
                    g.riemannLower α β μ ν x) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]

private theorem frameRiemann_ricciSq {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ b : Fin 4, ∑ d : Fin 4, sigDiag 3 s b * sigDiag 3 s d *
        (∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a d) *
        (∑ c : Fin 4, sigDiag 3 s c * e.frameRiemann x c b c d) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        g.inv x μ α * g.inv x ν β * g.ricci μ ν x * g.ricci α β x := by
  simp_rw [e.frameRiemann_ricci hx, e.inv_metric_eq hx]
  symm
  calc
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ b : Fin 4, sigDiag 3 s b * e.frame x μ b * e.frame x α b) *
        (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x β d) *
        g.ricci μ ν x * g.ricci α β x
      = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (∑ α : Fin 4, ∑ β : Fin 4, e.frame x α b * e.frame x β d * g.ricci α β x) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        have hpull : ∀ α β : Fin 4,
            (∑ b : Fin 4, sigDiag 3 s b * e.frame x μ b * e.frame x α b) *
            (∑ d : Fin 4, sigDiag 3 s d * e.frame x ν d * e.frame x β d) *
            g.ricci μ ν x * g.ricci α β x =
            ∑ b : Fin 4, ∑ d : Fin 4,
              sigDiag 3 s b * sigDiag 3 s d *
                (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
                (e.frame x α b * e.frame x β d * g.ricci α β x) := by
          intro α β
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hpull]
        rw [Finset.sum_comm]
        trans (∑ β, ∑ b, ∑ α, ∑ d, sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (e.frame x α b * e.frame x β d * g.ricci α β x))
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ β, ∑ d, ∑ α, sigDiag 3 s b * sigDiag 3 s d *
              (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
              (e.frame x α b * e.frame x β d * g.ricci α β x))
          · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum ..).symm
    _ = ∑ b : Fin 4, ∑ d : Fin 4, sigDiag 3 s b * sigDiag 3 s d *
          (∑ μ : Fin 4, ∑ ν : Fin 4, e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
          (∑ α : Fin 4, ∑ β : Fin 4, e.frame x α b * e.frame x β d * g.ricci α β x) := by
        rw [Finset.sum_comm]
        trans (∑ ν, ∑ b, ∑ μ, ∑ d, sigDiag 3 s b * sigDiag 3 s d *
            (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
            (∑ α, ∑ β, e.frame x α b * e.frame x β d * g.ricci α β x))
        · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          trans (∑ ν, ∑ d, ∑ μ, sigDiag 3 s b * sigDiag 3 s d *
              (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) *
              (∑ α, ∑ β, e.frame x α b * e.frame x β d * g.ricci α β x))
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            rw [show sigDiag 3 s b * sigDiag 3 s d *
                  (∑ μ : Fin 4, ∑ ν : Fin 4, e.frame x μ b * e.frame x ν d * g.ricci μ ν x) =
                  ∑ μ : Fin 4, ∑ ν : Fin 4,
                    sigDiag 3 s b * sigDiag 3 s d *
                      (e.frame x μ b * e.frame x ν d * g.ricci μ ν x) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => Finset.mul_sum ..]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => (Finset.sum_mul ..).symm

private theorem frameRiemann_scalar {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    ∑ a : Fin 4, ∑ b : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b a b =
      g.scalarCurvature x := by
  calc
    ∑ a : Fin 4, ∑ b : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b a b
      = ∑ b : Fin 4, sigDiag 3 s b * ∑ a : Fin 4, sigDiag 3 s a * e.frameRiemann x a b a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b : Fin 4, sigDiag 3 s b *
          ∑ σ : Fin 4, ∑ ν : Fin 4, e.frame x σ b * e.frame x ν b * g.ricci σ ν x := by
        refine Finset.sum_congr rfl fun b _ => by rw [e.frameRiemann_ricci hx b b]
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4, g.inv x σ ν * g.ricci σ ν x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [e.inv_metric_eq hx σ ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = g.scalarCurvature x := rfl

/-- **Theorem 1 (4D Pfaffian–Gauss–Bonnet identity)**: for a `C^2` orthonormal coframe `e`
of a 4D metric `g` of signature `(s, +, +, +)` (`s^2 = 1`), the Cartan curvature Pfaffian
density equals `det(e) * 𝒢`:
`e.pfaffianDensity x = (e.coframe x).det * g.gaussBonnetDensity x`. -/
theorem pfaffianDensity_eq_det_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    e.pfaffianDensity x = (e.coframe x).det * g.gaussBonnetDensity x := by
  have hg2 : g.IsSmooth 2 := e.metric_isSmooth he
  have hpf :
      e.pfaffianDensity x =
        (e.coframe x).det *
          ((1 / 4 : ℝ) *
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
                leviCivita4 a b c d * leviCivita4 p q r t *
                  (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
                  (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) := by
    unfold pfaffianDensity
    have hinner : ∀ a b c d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.curvForm a b μ ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        (e.coframe x).det *
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            leviCivita4 a b c d * leviCivita4 p q r t *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t) := by
      intro a b c d
      simp_rw [e.curvForm_eq_sum_frameRiemann hx he]
      have hexp : ∀ μ ν ρ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (∑ p : Fin 4, ∑ q : Fin 4,
              sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν) *
            (∑ r : Fin 4, ∑ t : Fin 4,
              sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t * e.coframe x r ρ * e.coframe x t σ) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            (leviCivita4 a b c d *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
            (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ) := by
        intro μ ν ρ σ
        rw [show (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
              (∑ p : Fin 4, ∑ q : Fin 4,
                sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q * e.coframe x p μ * e.coframe x q ν) =
              ∑ p : Fin 4, (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
                (∑ q : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                  e.coframe x p μ * e.coframe x q ν) from Finset.mul_sum ..,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
              (∑ q : Fin 4, sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                e.coframe x p μ * e.coframe x q ν) =
              ∑ q : Fin 4, (leviCivita4 a b c d * leviCivita4 μ ν ρ σ) *
                (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q *
                  e.coframe x p μ * e.coframe x q ν) from Finset.mul_sum ..,
            Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hexp]
      rw [sum_comm_4_4 (fun μ ν ρ σ p q r t =>
        (leviCivita4 a b c d *
          (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
          (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
        (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
          e.coframe x r ρ * e.coframe x t σ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hfactor :
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (leviCivita4 a b c d *
              (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
              (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
            (leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ) =
          (leviCivita4 a b c d *
            (sigDiag 3 s a * sigDiag 3 s b * e.frameRiemann x a b p q) *
            (sigDiag 3 s c * sigDiag 3 s d * e.frameRiemann x c d r t)) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * e.coframe x p μ * e.coframe x q ν *
              e.coframe x r ρ * e.coframe x t σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
      rw [hfactor, sum_leviCivita4_matrix_mul]
      ring
    simp_rw [hinner]
    rw [← mul_assoc, mul_comm (e.coframe x).det (1 / 4 : ℝ), mul_assoc]
    refine congrArg ((1 / 4 : ℝ) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  rw [hpf]
  refine congrArg ((e.coframe x).det * ·) ?_
  have hRf1 : ∀ a b p q, e.frameRiemann x a b p q = -e.frameRiemann x b a p q := by
    intro a b p q
    unfold frameRiemann
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [g.riemannLower_antisymm_first hx hg2 β α μ ν]; ring
  have hRf2 : ∀ a b p q, e.frameRiemann x a b p q = -e.frameRiemann x a b q p := by
    intro a b p q
    unfold frameRiemann
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [g.riemannLower_antisymm_last α β ν μ x]; ring
  have hRf3 : ∀ a b p q, e.frameRiemann x a b p q = e.frameRiemann x p q a b := by
    intro a b p q
    unfold frameRiemann
    have hcomm : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ α, ∑ β, ∑ μ, ∑ ν, F α β μ ν) = (∑ μ, ∑ ν, ∑ α, ∑ β, F α β μ ν) := by
      intro F
      rw [Finset.sum_comm]
      trans (∑ β, ∑ μ, ∑ α, ∑ ν, F α β μ ν)
      · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        trans (∑ β, ∑ ν, ∑ α, F α β μ ν)
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [g.riemannLower_pair_symm hx hg2 α β μ ν]; ring
  rw [pfaffian_frame_algebra (sigDiag 3 s) (e.frameRiemann x) hRf1 hRf2 hRf3]
  unfold MetricField.gaussBonnetDensity
  rw [e.frameRiemann_kretschmann hx, e.frameRiemann_ricciSq hx, e.frameRiemann_scalar hx]

/-- Corollary of Theorem 1 for an oriented orthonormal coframe (`0 < det e`):
`e.pfaffianDensity x = g.volDensity x * g.gaussBonnetDensity x`. -/
theorem pfaffianDensity_eq_volDensity_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    e.pfaffianDensity x = g.volDensity x * g.gaussBonnetDensity x := by
  rw [e.pfaffianDensity_eq_det_mul_gaussBonnet hx he, e.det_eq_volDensity hx hpos]

end OrthonormalCoframe

end PseudoRiemannian
