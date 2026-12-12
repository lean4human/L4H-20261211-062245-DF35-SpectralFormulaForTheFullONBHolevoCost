import Target

open Matrix
open scoped ComplexConjugate

variable {d : ℕ} {B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ}
  {ρ : Matrix (Fin d) (Fin d) ℂ}

lemma df_tr_prod (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (X * Y).trace = ∑ p : Fin d × Fin d, X p.1 p.2 * Y p.2 p.1 := by
  simp [Fintype.sum_prod_type, trace, mul_apply]

noncomputable def df_Q (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin (d ^ 2 - 1)) ℂ :=
  of fun p j => B j p.1 p.2

noncomputable def df_R (B : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d ^ 2 - 1)) (Fin d × Fin d) ℂ :=
  of fun j p => B j p.2 p.1

lemma df_rq (h : IsTracelessHermitianONB d B) : df_R B * df_Q B = 1 := by
  ext j k
  rw [mul_apply, one_apply, ← h.2.2 j k, trace_mul_comm, df_tr_prod]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

lemma df_complete (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (p q : Fin d × Fin d) :
    (df_Q B * df_R B) p q =
      (if p = q then 1 else 0) -
        (1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2 * ((d : ℂ)⁻¹ *
          (1 : Matrix (Fin d) (Fin d) ℂ) q.2 q.1) := by
  let C : Option (Fin (d ^ 2 - 1)) → Matrix (Fin d) (Fin d) ℂ :=
    fun i => i.elim 1 B
  let D : Option (Fin (d ^ 2 - 1)) → Matrix (Fin d) (Fin d) ℂ :=
    fun i => i.elim ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) B
  let Q : Matrix (Fin d × Fin d) (Option (Fin (d ^ 2 - 1))) ℂ :=
    of fun a j => C j a.1 a.2
  let R : Matrix (Option (Fin (d ^ 2 - 1))) (Fin d × Fin d) ℂ :=
    of fun j a => D j a.2 a.1
  have hne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hr : R * Q = 1 := by
    ext i j
    rw [mul_apply, one_apply]
    trans (C j * D i).trace
    · rw [df_tr_prod]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    cases i <;> cases j <;> simp [C, D, trace_smul, h.2.1, h.2.2, hne, eq_comm]
  have hc : Fintype.card (Option (Fin (d ^ 2 - 1))) = Fintype.card (Fin d × Fin d) := by
    simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_prod, ← sq]
    have : 1 ≤ d ^ 2 := by nlinarith
    omega
  have hqr : Q * R = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hc).some).mp hr
  have e := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M p q) hqr
  change (Q * R) p q = (1 : Matrix _ _ ℂ) p q at e
  rw [mul_apply, Fintype.sum_option, one_apply] at e
  rw [mul_apply, eq_sub_iff_add_eq, add_comm]
  exact e

lemma df_expand_entry (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (X : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) :
    ∑ j, B j p.1 p.2 * (X * B j).trace =
      X p.1 p.2 - (1 : Matrix (Fin d) (Fin d) ℂ) p.1 p.2 * ((d : ℂ)⁻¹ * X.trace) := by
  let V : Matrix (Fin d × Fin d) Unit ℂ := of fun a _ => X a.1 a.2
  have hv (j) : (X * B j).trace = (df_R B * V) j () := by
    rw [df_tr_prod, mul_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp_rw [hv]
  change (df_Q B * (df_R B * V)) p () = _
  rw [← Matrix.mul_assoc, mul_apply]
  simp_rw [df_complete hd h, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp [V, one_apply, Fintype.sum_prod_type, trace]

lemma df_sq_sum (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B) :
    ∑ j, B j * B j = ((d : ℂ) - (d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [mul_apply]
  rw [Finset.sum_comm]
  change ∑ c, (df_Q B * df_R B) (a,c) (b,c) = _
  simp_rw [df_complete hd h, Finset.sum_sub_distrib]
  simp [one_apply]
  split <;> simp_all

lemma df_theta (h : IsTracelessHermitianONB d B) (hr : ρ.IsHermitian) (j) :
    (theta d B ρ j : ℂ) = (ρ * B j).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (ρ * B j).trace = _
  rw [← trace_conjTranspose, conjTranspose_mul, hr.eq, (h.1 j).eq, trace_mul_comm]

lemma df_regular (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (hr : ρ.IsHermitian) (ht : ρ.trace = 1) :
    holevoCost d B ρ = (d : ℝ) - purity ρ + traceNormReal ((Zmat d B ρ).map Complex.im) := by
  have hs : ∑ j, Zmat d B ρ j j = (d : ℂ) - (d : ℂ)⁻¹ := by
    change ∑ j, (ρ * B j * B j).trace = _
    simp_rw [Matrix.mul_assoc, ← trace_sum, ← Matrix.mul_sum, df_sq_sum hd h]
    simp [ht]
  have he : ∑ j, (ρ * B j).trace • B j =
      ρ - (d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext a b
    rw [Matrix.sum_apply]
    simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, ht, mul_one, mul_comm] using
      df_expand_entry hd h ρ (a,b)
  have hp := congrArg (fun X => (ρ * X).trace) he
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    Matrix.mul_sub, trace_sub, ht, mul_one] at hp
  have hθ : (↑(∑ j, theta d B ρ j ^ 2) : ℂ) = (ρ * ρ).trace - (d : ℂ)⁻¹ := by
    push_cast
    simp_rw [df_theta h hr, sq]
    exact hp
  have hz := congrArg Complex.re hs
  have hx := congrArg Complex.re hθ
  simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hz hx
  unfold holevoCost purity
  rw [hz, hx]
  ring

-- Compare the real spectral decomposition with a diagonal action on matrix entries.
lemma df_norm_aux {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix ι (Fin m) ℂ) (R : Matrix (Fin m) ι ℂ)
    (s : ι → ℝ) (hs : ∀ p, 0 ≤ s p) (hr : R * Q = 1)
    (hp : ∀ p, (s p : ℂ) * (Q * R) p p = s p)
    (hg : Q * (Aᴴ * A).map Complex.ofRealHom =
      diagonal (fun p => (s p : ℂ) ^ 2) * Q) :
    traceNormReal A = ∑ p, s p := by
  let H := isHermitian_conjTranspose_mul_self A
  let U : Matrix (Fin m) (Fin m) ℝ := H.eigenvectorUnitary
  let V := U.map Complex.ofRealHom
  let W := (star U).map Complex.ofRealHom
  have hu : W * V = 1 := by
    have he : star U * U = 1 := H.eigenvectorUnitary.property.1
    unfold W V
    rw [← Matrix.map_mul, he, Matrix.map_one _ (map_zero _) (map_one _)]
  have hev : (Aᴴ * A) * U = U * diagonal H.eigenvalues := by
    have he : star U * U = 1 := H.eigenvectorUnitary.property.1
    have ht : Aᴴ * A = U * diagonal H.eigenvalues * star U := H.spectral_theorem
    conv_lhs => rw [ht, Matrix.mul_assoc, he, Matrix.mul_one]
  have hv : (Aᴴ * A).map Complex.ofRealHom * V =
      V * diagonal (fun j => (H.eigenvalues j : ℂ)) := by
    unfold V
    rw [← Matrix.map_mul, hev, Matrix.map_mul]
    congr 1
    ext i j
    simp [diagonal_apply, apply_ite Complex.ofRealHom]
  have heq : (Q * V) * diagonal (fun j => (H.eigenvalues j : ℂ)) =
      diagonal (fun p => (s p : ℂ) ^ 2) * (Q * V) := by
    rw [Matrix.mul_assoc, ← hv, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  let D := diagonal (fun j => (↑(Real.sqrt (H.eigenvalues j)) : ℂ))
  have hroot : Q * V * D = diagonal (fun p => (s p : ℂ)) * (Q * V) := by
    ext p j
    unfold D
    rw [mul_diagonal, diagonal_mul]
    by_cases hz : (Q * V) p j = 0
    · rw [hz, zero_mul, mul_zero]
    have hh := congrArg (fun M : Matrix ι (Fin m) ℂ => M p j) heq
    simp only [mul_diagonal, diagonal_mul] at hh
    rw [mul_comm] at hh
    have hh' : H.eigenvalues j = s p ^ 2 := by
      exact_mod_cast mul_right_cancel₀ hz hh
    rw [hh', Real.sqrt_sq (hs p), mul_comm]
  have hid : W * R * (Q * V) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc W R Q, hr, Matrix.mul_one, hu]
  have hvw : V * W = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu
  have htr : D.trace = ∑ p, (s p : ℂ) := by
    calc
      D.trace = ((W * R) * ((Q * V) * D)).trace := by
        rw [← Matrix.mul_assoc, hid, Matrix.one_mul]
      _ = ((diagonal (fun p => (s p : ℂ)) * (Q * R))).trace := by
        rw [hroot, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc Q V,
          ← Matrix.mul_assoc V W, hvw, Matrix.one_mul]
      _ = _ := by simp [trace, diagonal_mul, hp]
  unfold D at htr
  rw [trace_diagonal] at htr
  unfold traceNormReal
  exact_mod_cast htr

lemma df_conj_z (h : IsTracelessHermitianONB d B) (hr : ρ.IsHermitian) (j k) :
    conj (Zmat d B ρ j k) = Zmat d B ρ k j := by
  change star (ρ * B j * B k).trace = (ρ * B k * B j).trace
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, (h.1 k).eq,
    (h.1 j).eq, hr.eq, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]

lemma df_comm (h : IsTracelessHermitianONB d B) (hr : ρ.IsHermitian) (j k) :
    ((B k * ρ - ρ * B k) * B j).trace =
      2 * Complex.I * (↑(Zmat d B ρ j k).im : ℂ) := by
  rw [Matrix.sub_mul, trace_sub, ← trace_mul_cycle ρ (B j) (B k)]
  change Zmat d B ρ j k - Zmat d B ρ k j = _
  rw [← df_conj_z h hr j k, Complex.sub_conj]
  push_cast
  ring

lemma df_action (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (hr : ρ.IsHermitian) (x : Fin d → ℝ)
    (hx : ρ = diagonal (fun a => (x a : ℂ))) :
    df_Q B * ((Zmat d B ρ).map Complex.im).map Complex.ofRealHom =
      diagonal (fun p : Fin d × Fin d => Complex.I * (↑(x p.1) - ↑(x p.2)) / 2) * df_Q B := by
  ext p k
  have he := df_expand_entry hd h (B k * ρ - ρ * B k) p
  have ht : (B k * ρ - ρ * B k).trace = 0 := by
    rw [trace_sub, trace_mul_comm, sub_self]
  simp only [ht, mul_zero, sub_zero, df_comm h hr] at he
  rw [Matrix.sub_apply, hx, mul_diagonal, diagonal_mul] at he
  rw [mul_apply, diagonal_mul, hx]
  apply mul_left_cancel₀ (show (2 : ℂ) * Complex.I ≠ 0 by simp)
  rw [Finset.mul_sum]
  have hcast (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl
  simp only [df_Q, of_apply, map_apply, hcast]
  calc
    _ = ∑ j, B j p.1 p.2 * (2 * Complex.I * (↑(Zmat d B (diagonal fun a => (x a : ℂ)) j k).im : ℂ)) :=
      Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [he]
      linear_combination -(↑(x p.1) - ↑(x p.2) : ℂ) * B k p.1 p.2 * Complex.I_sq

lemma df_gram (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (hr : ρ.IsHermitian) (x : Fin d → ℝ)
    (hx : ρ = diagonal (fun a => (x a : ℂ))) :
    let A := (Zmat d B ρ).map Complex.im
    df_Q B * (Aᴴ * A).map Complex.ofRealHom =
      diagonal (fun p : Fin d × Fin d => (↑(|x p.1 - x p.2| / 2) : ℂ) ^ 2) * df_Q B := by
  intro A
  have ht : Aᴴ = -A := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext j k
    change (Zmat d B ρ k j).im = -(Zmat d B ρ j k).im
    rw [← df_conj_z h hr j k, Complex.conj_im]
  have hn : (-A).map Complex.ofRealHom = -(A.map Complex.ofRealHom) := by
    ext i j
    simp
  have ha := df_action hd h hr x hx
  unfold A at ht hn ⊢
  rw [ht, Matrix.map_mul, hn, ← Matrix.mul_assoc, Matrix.mul_neg, ha, Matrix.neg_mul,
    Matrix.mul_assoc, ha, ← Matrix.mul_assoc, diagonal_mul_diagonal, ← Matrix.neg_mul]
  congr 1
  ext p q
  simp only [Matrix.neg_apply, diagonal_apply]
  split
  · rw [← Complex.ofReal_pow, div_pow, sq_abs]
    push_cast
    linear_combination -(↑(x p.1) - ↑(x p.2) : ℂ)^2 / 4 * Complex.I_sq
  · simp

lemma df_diag_norm (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (hr : ρ.IsHermitian) (x : Fin d → ℝ)
    (hx : ρ = diagonal (fun a => (x a : ℂ))) :
    traceNormReal ((Zmat d B ρ).map Complex.im) =
      ∑ p : Fin d × Fin d, |x p.1 - x p.2| / 2 := by
  apply df_norm_aux _ (df_Q B) (df_R B) _ (fun p => by positivity)
    (df_rq h) _ (df_gram hd h hr x hx)
  intro p
  rw [df_complete hd h]
  by_cases hp : p.1 = p.2 <;> simp [one_apply, hp]

lemma df_spectral (hd : 2 ≤ d) (h : IsTracelessHermitianONB d B)
    (hr : ρ.IsHermitian) :
    traceNormReal ((Zmat d B ρ).map Complex.im) =
      (∑ p : Fin d × Fin d, |hr.eigenvalues p.1 - hr.eigenvalues p.2| / 2) ∧
    purity ρ = ∑ a, hr.eigenvalues a ^ 2 := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix (Fin d) (Fin d) ℂ) (star hr.eigenvectorUnitary)
  have hh (M : Matrix (Fin d) (Fin d) ℂ) (hm : M.IsHermitian) : (f M).IsHermitian := by
    change star (f M) = f M
    rw [← map_star, star_eq_conjTranspose, hm.eq]
  have ht (M : Matrix (Fin d) (Fin d) ℂ) : (f M).trace = M.trace := Matrix.trace_map f M
  have he : f ρ = diagonal (fun a => (hr.eigenvalues a : ℂ)) :=
    hr.conjStarAlgAut_star_eigenvectorUnitary
  have hb : IsTracelessHermitianONB d (fun j => f (B j)) := by
    refine ⟨fun j => hh _ (h.1 j), fun j => (ht _).trans (h.2.1 j), ?_⟩
    intro j k
    rw [← map_mul, ht, h.2.2]
  have hz : Zmat d B ρ = Zmat d (fun j => f (B j)) (f ρ) := by
    ext j k
    change (ρ * B j * B k).trace = (f ρ * f (B j) * f (B k)).trace
    rw [← map_mul, ← map_mul, ht]
  constructor
  · rw [hz]
    exact df_diag_norm hd hb (hh _ hr) _ he
  · unfold purity
    rw [← ht, map_mul, he, diagonal_mul_diagonal, trace_diagonal]
    simp [Complex.re_sum, sq]

lemma df_pairs (x : Fin d → ℝ) :
    (∑ p : Fin d × Fin d, |x p.1 - x p.2| / 2) =
      ∑ a, ∑ b, if a < b then |x a - x b| else 0 := by
  let f (a b : Fin d) := if a < b then |x a - x b| else (0 : ℝ)
  have ht (a b) : |x a - x b| = f a b + f b a := by
    rcases lt_trichotomy a b with h | h | h
    · simp [f, h, not_lt.mpr h.le]
    · simp [f, h]
    · simp [f, h, not_lt.mpr h.le, abs_sub_comm (x a) (x b)]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, |x a - x b| / 2) = ∑ a, ∑ b, f a b
  simp_rw [ht, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => f b a)]
  change ((∑ a, ∑ b, f a b) + ∑ a, ∑ b, f a b) / 2 = ∑ a, ∑ b, f a b
  ring

lemma df_gap_bound (x : Fin d → ℝ) (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    (d : ℝ) * (∑ i, x i ^ 2) - 1 ≤ ∑ p : Fin d × Fin d, |x p.1 - x p.2| / 2 := by
  have hu (i) : x i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have he (a : Fin d) : ∑ b, (x a - x b) ^ 2 =
      (d : ℝ) * x a ^ 2 - 2 * x a + ∑ b, x b ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs, mul_one]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ b, (x a - x b) ^ 2 / 2 := by
      simp_rw [← Finset.sum_div, he]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have ht : |x a - x b| ≤ 1 := abs_le.mpr ⟨by linarith [hn a, hu b], by linarith [hn b, hu a]⟩
      nlinarith [sq_abs (x a - x b), abs_nonneg (x a - x b)]

open scoped ComplexOrder in
theorem wishpool_solution : wishpool_target_prop := by
  intro d hd B h ρ hr ht
  obtain ⟨hz, hp⟩ := df_spectral hd h hr.isHermitian
  have hs := hr.isHermitian.trace_eq_sum_eigenvalues
  rw [ht] at hs
  have hs' : ∑ i, hr.isHermitian.eigenvalues i = 1 := by
    have he : (∑ i, (hr.isHermitian.eigenvalues i : ℂ)) = 1 := hs.symm
    exact_mod_cast he
  rw [df_regular hd h hr.isHermitian ht, hz]
  constructor
  · rw [df_pairs]
  · rw [hp]
    linarith [df_gap_bound _ hr.eigenvalues_nonneg hs']
