import Mathlib

open Matrix
open scoped ComplexOrder

/-- Source Sec. 1: a basis `B_1,…,B_n`, `n = d^2-1`, of the traceless Hermitian
`d×d` matrices with `tr(B_j B_k) = δ_{jk}` (an orthonormal family of `d^2-1`
elements in the `(d^2-1)`-dimensional real space is automatically a basis). -/
def IsTracelessHermitianONB (d : ℕ) (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ j, (B j).IsHermitian) ∧ (∀ j, (B j).trace = 0) ∧
    (∀ j k, (B j * B k).trace = if j = k then 1 else 0)

/-- Source Sec. 1: `θ_j = tr(ρ B_j)` (coordinates of `ρ = I/d + ∑ θ_j B_j`). -/
noncomputable def theta (d : ℕ) (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin (d ^ 2 - 1)) : ℝ :=
  (ρ * B j).trace.re

/-- Source Sec. 1: purity `P = tr(ρ^2)`. -/
noncomputable def purity {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (ρ * ρ).trace.re

/-- Source Sec. 1: `Z_{jk} = tr(ρ B_j B_k)`. -/
noncomputable def Zmat (d : ℕ) (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d ^ 2 - 1)) (Fin (d ^ 2 - 1)) ℂ :=
  Matrix.of fun j k => (ρ * B j * B k).trace

/-- Trace norm `‖A‖_1` (sum of singular values) of a real square matrix:
`∑_i √(eigenvalue_i (Aᵀ A))`. -/
noncomputable def traceNormReal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Source Eq. (costs): identity-weight Holevo cost
`C_H = tr Z + ‖Im Z‖_1 - ∑_j θ_j^2` (Im entrywise). -/
noncomputable def holevoCost (d : ℕ) (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ j, (Zmat d B ρ j j).re) + traceNormReal ((Zmat d B ρ).map Complex.im)
    - ∑ j, (theta d B ρ j) ^ 2

/-- Lemma (spectral formula): `C_H = d - P + ∑_{a<b} |λ_a - λ_b|`, and in particular
`C_H ≥ (d-1)(1+P)`. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ,
    IsTracelessHermitianONB d B →
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ∀ hρ : ρ.PosSemidef, ρ.trace = 1 →
      holevoCost d B ρ = (d : ℝ) - purity ρ +
        ∑ a : Fin d, ∑ b : Fin d,
          (if a < b then |hρ.isHermitian.eigenvalues a - hρ.isHermitian.eigenvalues b| else 0)
      ∧ ((d : ℝ) - 1) * (1 + purity ρ) ≤ holevoCost d B ρ
