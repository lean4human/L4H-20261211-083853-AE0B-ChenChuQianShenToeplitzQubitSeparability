import Target

private noncomputable def coeffs_AE0B : Fin 3 → ℝ
  | 0 => 1 / 3
  | 1 => 0
  | 2 => 1 / 3

private noncomputable def dicke_AE0B : Fin 3 → (Fin 2 → Fin 2) → ℂ := fun j word =>
  if (Finset.univ.filter (fun k => word k = 0)).card = j.val then
    (↑(Real.sqrt (Nat.choose 2 j.val : ℝ)) : ℂ)⁻¹
  else 0

private def offset_AE0B : Fin 3 → Fin 3 → Fin 3 := fun i j =>
  if i.val ≤ j.val then
    ⟨j.val - i.val, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  else
    ⟨i.val - j.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private noncomputable def rho_AE0B : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun u w =>
  Finset.univ.sum fun i : Fin 3 =>
    Finset.univ.sum fun j : Fin 3 =>
      (coeffs_AE0B (offset_AE0B i j) : ℂ) * dicke_AE0B i u * star (dicke_AE0B j w)

private def w00 : Fin 2 → Fin 2 := fun _ => 0
private def w01 : Fin 2 → Fin 2 := fun k => if k = 0 then 0 else 1
private def w10 : Fin 2 → Fin 2 := fun k => if k = 0 then 1 else 0
private def w11 : Fin 2 → Fin 2 := fun _ => 1

private lemma rho_AE0B_eq (u w : Fin 2 → Fin 2) :
    rho_AE0B u w =
      ((1 / 3 : ℝ) : ℂ) * ((dicke_AE0B 0 u + dicke_AE0B 2 u) * star (dicke_AE0B 0 w + dicke_AE0B 2 w) +
        dicke_AE0B 1 u * star (dicke_AE0B 1 w)) := by
  unfold rho_AE0B
  simp [Fin.sum_univ_three, offset_AE0B, coeffs_AE0B]
  ring

private lemma inv_sqrt3_mul_self :
    (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((1 / 3 : ℝ) : ℂ) := by
  have hsq : (Real.sqrt 3 : ℝ) * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv]
  have hmul : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by exact_mod_cast hsq
  rw [hmul]
  norm_num

private lemma rho_AE0B_eq_mat :
    rho_AE0B =
      Matrix.vecMulVec (fun u => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (dicke_AE0B 0 u + dicke_AE0B 2 u))
          (star (fun u => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (dicke_AE0B 0 u + dicke_AE0B 2 u))) +
      Matrix.vecMulVec (fun u => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * dicke_AE0B 1 u)
          (star (fun u => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * dicke_AE0B 1 u)) := by
  ext u w
  simp only [rho_AE0B_eq, Matrix.vecMulVec_apply, Matrix.add_apply, Pi.star_apply, star_mul]
  have h3 := inv_sqrt3_mul_self
  calc ((1 / 3 : ℝ) : ℂ) *
        ((dicke_AE0B 0 u + dicke_AE0B 2 u) * star (dicke_AE0B 0 w + dicke_AE0B 2 w) +
          dicke_AE0B 1 u * star (dicke_AE0B 1 w))
      = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
        ((dicke_AE0B 0 u + dicke_AE0B 2 u) * star (dicke_AE0B 0 w + dicke_AE0B 2 w) +
          dicke_AE0B 1 u * star (dicke_AE0B 1 w)) := by rw [h3]
    _ = _ := by ring



private lemma card_filter_w00 : (Finset.univ.filter (fun k : Fin 2 => w00 k = 0)).card = 2 := by decide
private lemma card_filter_w01 : (Finset.univ.filter (fun k : Fin 2 => w01 k = 0)).card = 1 := by decide
private lemma card_filter_w10 : (Finset.univ.filter (fun k : Fin 2 => w10 k = 0)).card = 1 := by decide
private lemma card_filter_w11 : (Finset.univ.filter (fun k : Fin 2 => w11 k = 0)).card = 0 := by decide

private lemma dicke_vals :
    dicke_AE0B 0 w00 = 0 ∧ dicke_AE0B 1 w00 = 0 ∧ dicke_AE0B 2 w00 = 1 ∧
    dicke_AE0B 0 w01 = 0 ∧ dicke_AE0B 1 w01 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ dicke_AE0B 2 w01 = 0 ∧
    dicke_AE0B 0 w10 = 0 ∧ dicke_AE0B 1 w10 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ dicke_AE0B 2 w10 = 0 ∧
    dicke_AE0B 0 w11 = 1 ∧ dicke_AE0B 1 w11 = 0 ∧ dicke_AE0B 2 w11 = 0 := by
  simp [dicke_AE0B, card_filter_w00, card_filter_w01, card_filter_w10, card_filter_w11]

private lemma inv_sqrt2_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv]
  have hmul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hsq
  rw [hmul]
  norm_num

private lemma rho_entries :
    rho_AE0B w00 w00 = 1 / 3 ∧
    rho_AE0B w01 w01 = 1 / 6 ∧
    rho_AE0B w10 w10 = 1 / 6 ∧
    rho_AE0B w11 w11 = 1 / 3 ∧
    rho_AE0B w00 w11 = 1 / 3 ∧
    rho_AE0B w11 w00 = 1 / 3 := by
  rcases dicke_vals with ⟨h000, h100, h200, h001, h101, h201, h010, h110, h210, h011, h111, h211⟩
  have h2 := inv_sqrt2_mul_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rho_AE0B_eq, h000, h100, h200, h001, h101, h201, h010, h110, h210, h011, h111, h211, h2] <;>
    norm_num

private lemma univ_words :
    (Finset.univ : Finset (Fin 2 → Fin 2)) = {w00, w01, w10, w11} := by
  decide

private lemma rho_AE0B_trace : Matrix.trace rho_AE0B = 1 := by
  change Finset.univ.sum (fun w => rho_AE0B w w) = 1
  rw [univ_words]
  have hne : w00 ≠ w01 ∧ w00 ≠ w10 ∧ w00 ≠ w11 ∧ w01 ≠ w10 ∧ w01 ≠ w11 ∧ w10 ≠ w11 := by
    decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, or_self, not_false_eq_true]
  rcases rho_entries with ⟨h1, h2, h3, h4, _, _⟩
  rw [h1, h2, h3, h4]
  norm_num

private lemma ppt_term_nonneg (a b : Fin 2 → ℂ) :
    0 ≤ (a 0 * b 1 * star (a 0 * b 1) + a 1 * b 0 * star (a 1 * b 0) -
          a 0 * b 0 * star (a 1 * b 1) - a 1 * b 1 * star (a 0 * b 0)).re := by
  have heq :
      a 0 * b 1 * star (a 0 * b 1) + a 1 * b 0 * star (a 1 * b 0) -
        a 0 * b 0 * star (a 1 * b 1) - a 1 * b 1 * star (a 0 * b 0) =
      (a 0 * star (b 1) - a 1 * star (b 0)) * star (a 0 * star (b 1) - a 1 * star (b 0)) := by
    simp only [star_mul, star_sub, star_star]
    ring
  rw [heq]
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  rcases h 2 (le_refl 2) coeffs_AE0B (by
    let _ : PartialOrder ℂ := Complex.partialOrder
    change Matrix.PosSemidef rho_AE0B
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext u w
      simp only [Matrix.conjTranspose_apply, rho_AE0B_eq, star_mul, star_add, star_star]
      have h13 : star ((1 / 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by simp
      rw [h13]
      ring
    · intro x
      have hsum :
          star x ⬝ᵥ rho_AE0B.mulVec x =
            ((1 / 3 : ℝ) : ℂ) *
              (star (Finset.univ.sum fun u => star (dicke_AE0B 0 u + dicke_AE0B 2 u) * x u) *
                (Finset.univ.sum fun u => star (dicke_AE0B 0 u + dicke_AE0B 2 u) * x u) +
               star (Finset.univ.sum fun u => star (dicke_AE0B 1 u) * x u) *
                (Finset.univ.sum fun u => star (dicke_AE0B 1 u) * x u)) := by
        simp only [dotProduct, Matrix.mulVec, rho_AE0B_eq, Pi.star_apply, star_sum, star_mul, star_star]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
      rw [hsum, Complex.le_def]
      simp only [Complex.star_def, Complex.conj_mul', Complex.zero_re, Complex.zero_im,
        ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, trivial⟩) rho_AE0B_trace with
    ⟨m, weights, vectors, hwpos, _, _, hsep⟩
  have hsep' : ∀ u w, rho_AE0B u w =
      Finset.univ.sum fun s : Fin m => (weights s : ℂ) *
        ((Finset.univ.prod fun k : Fin 2 => vectors s k (u k)) *
          star (Finset.univ.prod fun k : Fin 2 => vectors s k (w k))) := hsep
  have hQ :
      (rho_AE0B w01 w01 + rho_AE0B w10 w10 - rho_AE0B w00 w11 - rho_AE0B w11 w00).re = -(1 / 3 : ℝ) := by
    rcases rho_entries with ⟨_, h01, h10, _, h0011, h1100⟩
    rw [h01, h10, h0011, h1100]
    norm_num
  have hQ_nonneg :
      0 ≤ (rho_AE0B w01 w01 + rho_AE0B w10 w10 - rho_AE0B w00 w11 - rho_AE0B w11 w00).re := by
    rw [hsep' w01 w01, hsep' w10 w10, hsep' w00 w11, hsep' w11 w00]
    simp only [Fin.prod_univ_two, w00, w01, w10, w11]
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    have hcomb :
        (Finset.univ.sum fun s : Fin m => (weights s : ℂ) * (vectors s 0 0 * vectors s 1 1 * star (vectors s 0 0 * vectors s 1 1))) +
        (Finset.univ.sum fun s : Fin m => (weights s : ℂ) * (vectors s 0 1 * vectors s 1 0 * star (vectors s 0 1 * vectors s 1 0))) -
        (Finset.univ.sum fun s : Fin m => (weights s : ℂ) * (vectors s 0 0 * vectors s 1 0 * star (vectors s 0 1 * vectors s 1 1))) -
        (Finset.univ.sum fun s : Fin m => (weights s : ℂ) * (vectors s 0 1 * vectors s 1 1 * star (vectors s 0 0 * vectors s 1 0))) =
        Finset.univ.sum fun s : Fin m =>
          (weights s : ℂ) *
            (vectors s 0 0 * vectors s 1 1 * star (vectors s 0 0 * vectors s 1 1) +
             vectors s 0 1 * vectors s 1 0 * star (vectors s 0 1 * vectors s 1 0) -
             vectors s 0 0 * vectors s 1 0 * star (vectors s 0 1 * vectors s 1 1) -
             vectors s 0 1 * vectors s 1 1 * star (vectors s 0 0 * vectors s 1 0)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hcomb, Complex.re_sum]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (le_of_lt (hwpos s)) (ppt_term_nonneg (vectors s 0) (vectors s 1))
  linarith
