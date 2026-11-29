import KellerZero.CompactReduction

/-!
# The reduction with one checking gadget, at degree seven

Stambler's map has degree 7, `3 n + 3 m` variables and a copy of the three-variable gadget for
every variable and every clause. `sevenMap φ L` has the same degree and the same three-variable
gadget, but `n + 1` copies of it and `3 n + ⌈m / 6⌉ + 5` variables: one variable counts the
false clauses (a polynomial of degree 6 in the first variables of the blocks), a chain tests
whether the count is zero, six values at a time, and one gadget checks the result.

`threeSAT_reduces_at_degree_seven`: the count of variables, the degree, the Jacobian determinant
and the zeros.
-/

namespace KellerZero.Seven

open MvPolynomial KellerZero

/-- The constant terms of the rescaled gadget. -/
noncomputable def shift : Fin 3 → MvPolynomial (Fin 3) ℤ := ![3, 0, 0]

/-- The rescaled gadget in its three variables: `ρ (12 F + (3, 0, 0))`. -/
noncomputable def gad (ρ : ℤ) : Fin 3 → MvPolynomial (Fin 3) ℤ :=
  fun k => C ρ * (12 * poly ℤ k + shift k)

theorem pderiv_shift (b k : Fin 3) : pderiv b (shift k) = 0 := by
  fin_cases k <;> simp [shift, pderiv_ofNat]

theorem det_gad (ρ : ℤ) : (Matrix.of fun a b => pderiv b (gad ρ a)).det = C (ρ ^ 3 * (-3456)) := by
  have h : (Matrix.of fun a b => pderiv b (gad ρ a))
      = (C (12 * ρ) : MvPolynomial (Fin 3) ℤ) • jacobian ℤ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.of_apply, gad, jacobian, Matrix.smul_apply, smul_eq_mul, pderiv_C, map_add,
      pderiv_mul, pderiv_ofNat, pderiv_shift, map_mul, map_ofNat]
    ring
  rw [h, Matrix.det_smul, det_jacobian, Fintype.card_fin, ← map_pow, ← map_mul]
  congr 1
  ring

theorem totalDegree_poly (k : Fin 3) : (poly ℤ k).totalDegree ≤ 7 := by
  fin_cases k <;> simp only [poly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    exact le_trans (by td) (by norm_num)

theorem totalDegree_gad (ρ : ℤ) (k : Fin 3) : (gad ρ k).totalDegree ≤ 7 := by
  have h := totalDegree_poly k
  have h3 : (shift k).totalDegree ≤ 0 := Deg.vec300 k
  unfold gad
  exact le_trans (by td) (by norm_num)

theorem aeval_gad {K : Type*} [Field K] (ρ : ℤ) (u : Fin 3 → K) (k : Fin 3) :
    aeval u (gad ρ k) = (ρ : K) * Hc k (u 0) (u 1) (u 2) := by
  fin_cases k <;> simp [gad, poly, shift, Hc, P, Q, R]

section Map

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The variables of the gadgets of the formula's variables, and of the computation. -/
abbrev Inner7 (n : ℕ) (κ : Type*) := Fin n × Fin 3 ⊕ κ

/-- All the variables: those of `Inner7`, and the three of the checking gadget. -/
abbrev PVar7 (n : ℕ) (κ : Type*) := Inner7 n κ ⊕ Fin 3

/-- `n` copies of the gadget, each in its own three variables. -/
noncomputable def blocks7 (n : ℕ) : Fin n × Fin 3 → MvPolynomial (Fin n × Fin 3) ℤ :=
  fun ia => rename (fun a => (ia.1, a)) (gad 1 ia.2)

/-- The gadgets and a computation on top of them. -/
noncomputable def inner7 (prog : κ → MvPolynomial (Inner7 n κ) ℤ) :
    Inner7 n κ → MvPolynomial (Inner7 n κ) ℤ :=
  Sum.elim (fun ia => rename Sum.inl (blocks7 n ia)) (fun c => X (Sum.inr c) - prog c)

/-- The checking gadget: `ρ H(v) - (ρ - out) (7, 24, 8)`. -/
noncomputable def checker7 (ρ : ℤ) (out : MvPolynomial (Inner7 n κ) ℤ) :
    Fin 3 → MvPolynomial (PVar7 n κ) ℤ :=
  fun k => rename Sum.inr (gad ρ k) - C (target k) * (C ρ - rename Sum.inl out)

/-- The whole map. -/
noncomputable def program7 (prog : κ → MvPolynomial (Inner7 n κ) ℤ) (ρ : ℤ)
    (out : MvPolynomial (Inner7 n κ) ℤ) : PVar7 n κ → MvPolynomial (PVar7 n κ) ℤ :=
  Sum.elim (fun a => rename Sum.inl (inner7 prog a)) (checker7 ρ out)

omit [Fintype κ] [DecidableEq κ] in
theorem det_blocks7 (n : ℕ) :
    (Matrix.of fun a b => pderiv b (blocks7 n a)).det = C ((-3456) ^ n) := by
  classical
  set M : Fin n → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n × Fin 3) ℤ) := fun i =>
    (rename (R := ℤ) (fun a : Fin 3 => ((i, a) : Fin n × Fin 3))).toRingHom.mapMatrix
      (Matrix.of fun a b => pderiv b (gad 1 a)) with hMdef
  have hsub : (Matrix.of fun a b => pderiv b (blocks7 n a))
      = (Matrix.blockDiagonal M).submatrix (Equiv.prodComm (Fin n) (Fin 3))
          (Equiv.prodComm (Fin n) (Fin 3)) := by
    refine Matrix.ext fun ia jb => ?_
    obtain ⟨i, a⟩ := ia
    obtain ⟨j, b⟩ := jb
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply, blocks7]
    by_cases hij : i = j
    · subst hij
      have hinj : Function.Injective (fun a : Fin 3 => ((i, a) : Fin n × Fin 3)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have h := pderiv_rename (R := ℤ) hinj b (gad 1 a)
      simp only [↓reduceIte, hMdef, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      exact h
    · simp only [hij, ↓reduceIte]
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      have := (vars_rename _ _) hmem
      simp only [Finset.mem_image] at this
      obtain ⟨c, -, hc⟩ := this
      exact hij (Prod.mk.inj hc).1
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have hM : ∀ i, (M i).det = C (-3456) := by
    intro i
    rw [hMdef]
    simp only
    rw [← RingHom.map_det, det_gad]
    change rename _ (C ((1 : ℤ) ^ 3 * (-3456))) = C (-3456)
    rw [rename_C]
    norm_num
  simp [hM]

/-- The Jacobian determinant of `n` gadgets, a triangular computation and a checking gadget. -/
theorem det_program7 (prog : κ → MvPolynomial (Inner7 n κ) ℤ) (ρ : ℤ)
    (out : MvPolynomial (Inner7 n κ) ℤ) (rank : κ → ℕ)
    (hprog : ∀ c d, rank c ≤ rank d → pderiv (Sum.inr d) (prog c) = 0) :
    (Matrix.of fun a b => pderiv b (program7 prog ρ out a)).det
      = C ((-3456) ^ n * (ρ ^ 3 * (-3456))) := by
  have hinner : (Matrix.of fun a b => pderiv b (inner7 prog a)).det = C ((-3456) ^ n) := by
    rw [inner7, det_jacobian_sum, det_blocks7, rename_C]
    rw [det_of_rank_unitriangular _ rank]
    · rw [mul_one]
    · intro c
      simp [hprog c c le_rfl]
    · intro c d hcd hr
      simp [hprog c d hr, Ne.symm hcd]
  have hD : (Matrix.of fun b b' : Fin 3 => pderiv (Sum.inr b') (checker7 (n := n) ρ out b))
      = (rename (R := ℤ) (Sum.inr : Fin 3 → PVar7 n κ)).toRingHom.mapMatrix
        (Matrix.of fun a b => pderiv b (gad ρ a)) := by
    refine Matrix.ext fun b b' => ?_
    have h := pderiv_rename (R := ℤ) (Sum.inr_injective (α := Inner7 n κ)) b' (gad ρ b)
    simp only [Matrix.of_apply, checker7, map_sub, pderiv_mul, pderiv_C,
      pderiv_inr_rename_inl, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [h]
    simp
  rw [program7, det_jacobian_sum, hinner, hD, ← RingHom.map_det, det_gad]
  change rename _ (C _) * rename _ (C _) = _
  rw [rename_C, rename_C, ← map_mul]

omit [Fintype κ] [DecidableEq κ] in
theorem totalDegree_program7 (prog : κ → MvPolynomial (Inner7 n κ) ℤ) (ρ : ℤ)
    (out : MvPolynomial (Inner7 n κ) ℤ) (hprog : ∀ c, (prog c).totalDegree ≤ 7)
    (hout : out.totalDegree ≤ 7) (a : PVar7 n κ) : (program7 prog ρ out a).totalDegree ≤ 7 := by
  rcases a with (⟨i, a⟩ | c) | k
  · simp only [program7, inner7, blocks7, Sum.elim_inl]
    exact Deg.rename _ (Deg.rename _ (Deg.rename _ (totalDegree_gad 1 a)))
  · have h := hprog c
    simp only [program7, inner7, Sum.elim_inl, Sum.elim_inr]
    refine Deg.rename _ ?_
    exact le_trans (by td) (by norm_num)
  · have h := totalDegree_gad ρ k
    simp only [program7, checker7, Sum.elim_inr]
    exact le_trans (Deg.sub (Deg.rename _ h)
      (Deg.mul (Deg.const _) (Deg.sub (Deg.const _) (Deg.rename _ hout)))) (by norm_num)

omit [Fintype κ] [DecidableEq κ] in
theorem program7_eq_zero_iff {K : Type*} [Field K] (prog : κ → MvPolynomial (Inner7 n κ) ℤ)
    (ρ : ℤ) (out : MvPolynomial (Inner7 n κ) ℤ) (v : PVar7 n κ → K) :
    (∀ a, aeval v (program7 prog ρ out a) = 0) ↔
      (∀ i k, (1 : K) * Hc k (v (Sum.inl (Sum.inl (i, 0)))) (v (Sum.inl (Sum.inl (i, 1))))
        (v (Sum.inl (Sum.inl (i, 2)))) = 0) ∧
      (∀ c, v (Sum.inl (Sum.inr c)) = aeval (fun a => v (Sum.inl a)) (prog c)) ∧
      (∀ k, (ρ : K) * Hc k (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))
        = (target k : K) * ((ρ : K) - aeval (fun a => v (Sum.inl a)) out)) := by
  constructor
  · intro h
    refine ⟨fun i k => ?_, fun c => ?_, fun k => ?_⟩
    · have := h (Sum.inl (Sum.inl (i, k)))
      simp only [program7, inner7, blocks7, Sum.elim_inl, aeval_rename, Function.comp_def,
        aeval_gad] at this
      simpa using this
    · have := h (Sum.inl (Sum.inr c))
      simp only [program7, inner7, Sum.elim_inl, Sum.elim_inr, aeval_rename, map_sub,
        aeval_X, Function.comp_def, sub_eq_zero] at this
      exact this
    · have := h (Sum.inr k)
      simp only [program7, checker7, Sum.elim_inr, aeval_rename, map_sub, map_mul,
        aeval_C, Function.comp_def, sub_eq_zero, aeval_gad] at this
      simpa using this
  · rintro ⟨h1, h2, h3⟩ ((⟨i, k⟩ | c) | k)
    · simp only [program7, inner7, blocks7, Sum.elim_inl, aeval_rename, Function.comp_def,
        aeval_gad]
      simpa using h1 i k
    · simp only [program7, inner7, Sum.elim_inl, Sum.elim_inr, aeval_rename, map_sub,
        aeval_X, Function.comp_def, sub_eq_zero]
      exact h2 c
    · simp only [program7, checker7, Sum.elim_inr, aeval_rename, map_sub, map_mul,
        aeval_C, Function.comp_def, sub_eq_zero, aeval_gad]
      simpa using h3 k

end Map

section Formula

variable {n m : ℕ}

/-- The falsity polynomial of a literal: `1 - x ^ 2` for a variable, `x ^ 2` for a negated one. -/
noncomputable def fals7 (L : ℕ) (l : Literal n) : MvPolynomial (Inner7 n (Comp L)) ℤ :=
  C l.const - C l.sign * X (Sum.inl (l.var, 0)) ^ 2

/-- The count variable. -/
noncomputable def count7 (L : ℕ) : MvPolynomial (Inner7 n (Comp L)) ℤ := X (Sum.inr (Sum.inl ()))

/-- The polynomial of each computation variable: the number of false clauses, and a chain that
multiplies in six factors `t - s` at a time. -/
noncomputable def prog7 (φ : Fin m → Clause n) (L : ℕ) :
    Comp L → MvPolynomial (Inner7 n (Comp L)) ℤ
  | Sum.inl _ => ∑ j, ∏ l, fals7 L (φ j l)
  | Sum.inr i => Fin.cases 1 (fun i' : Fin L =>
      X (Sum.inr (Sum.inr i'.castSucc))
        * ∏ t ∈ Finset.range 6, (C (6 * (i' : ℤ) + (t : ℤ) + 1) - count7 L)) i

/-- The result of the computation. -/
noncomputable def out7 (L : ℕ) : MvPolynomial (Inner7 n (Comp L)) ℤ :=
  X (Sum.inr (Sum.inr (Fin.last L)))

/-- The map at degree seven with one checking gadget, for a chain of length `L`. -/
noncomputable def sevenMap (φ : Fin m → Clause n) (L : ℕ) :
    PVar7 n (Comp L) → MvPolynomial (PVar7 n (Comp L)) ℤ :=
  program7 (prog7 φ L) ((6 * L).factorial : ℤ) (out7 L)

theorem card_pvar7 (L : ℕ) : Fintype.card (PVar7 n (Comp L)) = 3 * n + L + 5 := by
  simp [PVar7, Inner7, Comp]
  ring

theorem prog7_zero (φ : Fin m → Clause n) (L : ℕ) : prog7 φ L (Sum.inr 0) = 1 := rfl

theorem prog7_succ (φ : Fin m → Clause n) (L : ℕ) (i : Fin L) :
    prog7 φ L (Sum.inr i.succ)
      = X (Sum.inr (Sum.inr i.castSucc))
        * ∏ t ∈ Finset.range 6, (C (6 * (i : ℤ) + (t : ℤ) + 1) - count7 L) := rfl

theorem totalDegree_prog7 (φ : Fin m → Clause n) (L : ℕ) (c : Comp L) :
    (prog7 φ L c).totalDegree ≤ 7 := by
  rcases c with u | i
  · refine totalDegree_finsetSum_le fun j _ => ?_
    simp only [Fin.prod_univ_three, fals7]
    exact le_trans (by td) (by norm_num)
  · induction i using Fin.cases with
    | zero => rw [prog7_zero]; exact Deg.one.trans (by norm_num)
    | succ i =>
      rw [prog7_succ]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, count7]
      exact le_trans (by td) (by norm_num)

theorem pderiv_prog7 (φ : Fin m → Clause n) (L : ℕ) (c d : Comp L)
    (h : compactRank L c ≤ compactRank L d) : pderiv (Sum.inr d) (prog7 φ L c) = 0 := by
  rcases c with u | i
  · simp only [prog7, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Fin.prod_univ_three, fals7]
  · induction i using Fin.cases with
    | zero => rw [prog7_zero]; simp
    | succ i =>
      rw [prog7_succ]
      rcases d with u | j
      · simp [compactRank] at h
      · have hne : j ≠ i.castSucc := by
          intro hj
          simp [compactRank, hj] at h
        simp [count7, hne, pderiv_ofNat, Finset.prod_range_succ]

theorem det_sevenMap (φ : Fin m → Clause n) (L : ℕ) :
    (Matrix.of fun a b => pderiv b (sevenMap φ L a)).det
      = C ((-3456) ^ n * (((6 * L).factorial : ℤ) ^ 3 * (-3456))) :=
  det_program7 _ _ _ (compactRank L) (pderiv_prog7 φ L)

theorem totalDegree_sevenMap (φ : Fin m → Clause n) (L : ℕ) (a : PVar7 n (Comp L)) :
    (sevenMap φ L a).totalDegree ≤ 7 :=
  totalDegree_program7 _ _ _ (totalDegree_prog7 φ L) ((Deg.var _).trans (by norm_num)) a

section Zeros

variable {K : Type*} [Field K]

/-- The point of the block of variable `i`. -/
def blockPt7 {L : ℕ} (v : PVar7 n (Comp L) → K) (i : Fin n) : K × K × K :=
  (v (Sum.inl (Sum.inl (i, 0))), v (Sum.inl (Sum.inl (i, 1))), v (Sum.inl (Sum.inl (i, 2))))

theorem aeval_fals7 {L : ℕ} (v : PVar7 n (Comp L) → K) (l : Literal n) :
    aeval (fun a => v (Sum.inl a)) (fals7 L l) = 1 - l.value (blockPt7 v) := by
  unfold fals7 Literal.value Literal.sign Literal.const blockPt7
  split_ifs <;> simp

open Classical in
theorem aeval_count7 [CharZero K] {L : ℕ} (φ : Fin m → Clause n) (v : PVar7 n (Comp L) → K)
    (hw : ∀ i, H (blockPt7 v i) = (0, 0, 0)) :
    aeval (fun a => v (Sum.inl a)) (prog7 φ L (Sum.inl ()))
      = ((Finset.univ.filter fun j => ¬ ∃ k, (φ j k).Holds (decode (blockPt7 v))).card : K) := by
  simp only [prog7, map_sum, map_prod]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hprod : ∏ l, aeval (fun a => v (Sum.inl a)) (fals7 L (φ j l))
      = 1 - clauseValue (φ j) (blockPt7 v) := by
    simp [clauseValue, aeval_fals7]
  rw [hprod]
  by_cases hj : ∃ k, (φ j k).Holds (decode (blockPt7 v))
  · rw [clauseValue_of_holds hw (φ j) hj]
    simp [hj]
  · rw [clauseValue_of_not_holds hw (φ j) hj]
    simp [hj]

/-- The chain: `r i` is the product of `t + 1 - s` over `t < 6 i`. -/
theorem chain_eq6 {L : ℕ} (r : Fin (L + 1) → K) (s : K) (h0 : r 0 = 1)
    (hs : ∀ i : Fin L, r i.succ
      = r i.castSucc * ∏ t ∈ Finset.range 6, (6 * (i : K) + (t : K) + 1 - s))
    (i : Fin (L + 1)) : r i = ∏ t ∈ Finset.range (6 * (i : ℕ)), ((t : K) + 1 - s) := by
  induction i using Fin.induction with
  | zero => simp [h0]
  | succ i ih =>
    rw [hs i, ih]
    have : 6 * ((i.succ : Fin (L + 1)) : ℕ) = 6 * (i : ℕ) + 6 := by simp; ring
    rw [this, Finset.prod_range_add]
    simp only [Fin.val_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    push_cast
    ring

end Zeros

section Main

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem seven_chain (φ : Fin m → Clause n) (L : ℕ) (v : PVar7 n (Comp L) → K)
    (hc : ∀ c, v (Sum.inl (Sum.inr c)) = aeval (fun a => v (Sum.inl a)) (prog7 φ L c))
    (i : Fin (L + 1)) :
    v (Sum.inl (Sum.inr (Sum.inr i)))
      = ∏ t ∈ Finset.range (6 * (i : ℕ)), ((t : K) + 1 - v (Sum.inl (Sum.inr (Sum.inl ())))) := by
  refine chain_eq6 (fun i => v (Sum.inl (Sum.inr (Sum.inr i)))) _ ?_ ?_ i
  · have := hc (Sum.inr 0)
    simpa [prog7_zero] using this
  · intro i
    have := hc (Sum.inr i.succ)
    rw [prog7_succ] at this
    simpa [count7] using this

/-- A zero of the map gives a satisfying assignment. -/
theorem sat_of_zero7 (φ : Fin m → Clause n) (L : ℕ) (hL : m ≤ 6 * L) (v : PVar7 n (Comp L) → K)
    (hv : ∀ a, aeval v (sevenMap φ L a) = 0) : ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ := by
  classical
  obtain ⟨h1, h2, h3⟩ := (program7_eq_zero_iff _ _ _ v).mp hv
  have hw : ∀ i, H (blockPt7 v i) = (0, 0, 0) := by
    intro i
    have a0 := h1 i 0
    have a1 := h1 i 1
    have a2 := h1 i 2
    rw [one_mul] at a0 a1 a2
    unfold blockPt7
    rw [← Hc_eq, a0, a1, a2]
  refine ⟨decode (blockPt7 v), ?_⟩
  by_contra hno
  obtain ⟨j0, hj0⟩ := not_forall.mp hno
  set q := (Finset.univ.filter fun j => ¬ ∃ k, (φ j k).Holds (decode (blockPt7 v))).card with hq
  have hq1 : 1 ≤ q :=
    Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  have hqm : q ≤ 6 * L := by
    have : q ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    omega
  have hs : v (Sum.inl (Sum.inr (Sum.inl ()))) = (q : K) := by
    rw [h2 (Sum.inl ())]
    exact aeval_count7 φ v hw
  have hout : v (Sum.inl (Sum.inr (Sum.inr (Fin.last L)))) = 0 := by
    rw [seven_chain φ L v h2, hs]
    refine Finset.prod_eq_zero (i := q - 1) (by simp; omega) ?_
    have : ((q - 1 : ℕ) : K) + 1 = q := by exact_mod_cast Nat.sub_add_cancel hq1
    rw [this, sub_self]
  have hρ : (((6 * L).factorial : ℤ) : K) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (6 * L)
  have hy : ∀ k, Hc k (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) = (target k : K) := by
    intro k
    have h := h3 k
    simp only [out7, aeval_X, hout, sub_zero] at h
    have h' : (((6 * L).factorial : ℤ) : K) * Hc k (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))
        = (((6 * L).factorial : ℤ) : K) * (target k : K) := by rw [h]; ring
    exact mul_left_cancel₀ hρ h'
  refine H_ne_target (v (Sum.inr 0), v (Sum.inr 1), v (Sum.inr 2)) ?_
  rw [← Hc_eq, hy 0, hy 1, hy 2]
  simp [target]

theorem factorial_add_six (a : ℕ) :
    (a + 6).factorial = a.factorial * ((a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6)) := by
  simp only [Nat.factorial_succ]
  ring

/-- A satisfying assignment gives a zero of the map. -/
theorem zero_of_sat7 (φ : Fin m → Clause n) (L : ℕ) (σ : Fin n → Bool)
    (hσ : ∀ j, ∃ k, (φ j k).Holds σ) :
    ∃ v : PVar7 n (Comp L) → K, ∀ a, aeval v (sevenMap φ L a) = 0 := by
  classical
  let x : Fin n × Fin 3 → K := fun ia => pt (encode σ ia.1) ia.2
  let c : Comp L → K := Sum.elim (fun _ => 0) (fun i => ((6 * (i : ℕ)).factorial : K))
  let v : PVar7 n (Comp L) → K := Sum.elim (Sum.elim x c) (pt ((0 : K), (0 : K), (-1 / 4 : K)))
  have hblock : ∀ i, blockPt7 v i = encode σ i := by
    intro i
    simp [blockPt7, v, x, pt]
  have hw : ∀ i, H (blockPt7 v i) = (0, 0, 0) := fun i => by rw [hblock]; exact H_encode σ i
  have hdec : decode (blockPt7 v) = σ := by
    have : blockPt7 v = encode σ := funext hblock
    rw [this, decode_encode]
  have hH0 : ∀ k, Hc k ((0 : K)) 0 (-1 / 4) = 0 := by
    intro k
    fin_cases k <;> simp [Hc, P, Q, R]
    norm_num
  refine ⟨v, (program7_eq_zero_iff _ _ _ v).mpr ⟨fun i k => ?_, fun cc => ?_, fun k => ?_⟩⟩
  · have h := hw i
    unfold blockPt7 at h
    rw [← Hc_eq] at h
    simp only [Prod.mk.injEq] at h
    rw [one_mul]
    fin_cases k
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rcases cc with u | i
    · have : (Finset.univ.filter fun j => ¬ ∃ k, (φ j k).Holds σ) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ => not_not.mpr (hσ j)
      rw [aeval_count7 φ v hw, hdec, this]
      simp [v, c]
    · induction i using Fin.cases with
      | zero => simp [prog7_zero, v, c]
      | succ i =>
        rw [prog7_succ]
        have hf := factorial_add_six (6 * (i : ℕ))
        have hi : 6 * ((i : ℕ) + 1) = 6 * (i : ℕ) + 6 := by ring
        simp [count7, v, c, hi, hf, Finset.prod_range_succ]
        left
        ring
  · have hout : aeval (fun a => v (Sum.inl a)) (out7 (n := n) L)
        = (((6 * L).factorial : ℤ) : K) := by
      simp [out7, v, c]
    rw [hout, sub_self, mul_zero]
    simpa [v, pt] using Or.inr (hH0 k)

end Main

/-- **Stambler's theorem with one checking gadget, at his degree.** For every 3CNF formula `φ`
with `n` variables and `m` clauses, `sevenMap φ ⌈m / 6⌉` is a map of `3 n + ⌈m / 6⌉ + 5` integer
polynomials in as many variables, every one of degree at most seven, whose Jacobian determinant
is a nonzero constant, and which over every field of characteristic zero has a zero exactly
when `φ` is satisfiable. His map has `3 n + 3 m` variables. -/
theorem threeSAT_reduces_at_degree_seven (φ : Fin m → Clause n) :
    Fintype.card (PVar7 n (Comp ((m + 5) / 6))) = 3 * n + (m + 5) / 6 + 5 ∧
    (∀ a, (sevenMap φ ((m + 5) / 6) a).totalDegree ≤ 7) ∧
    (Matrix.of fun a b => pderiv b (sevenMap φ ((m + 5) / 6) a)).det
      = C ((-3456) ^ n * (((6 * ((m + 5) / 6)).factorial : ℤ) ^ 3 * (-3456))) ∧
    ((-3456 : ℤ) ^ n * (((6 * ((m + 5) / 6)).factorial : ℤ) ^ 3 * (-3456)) ≠ 0) ∧
    ∀ (K : Type) [Field K] [CharZero K],
      (∃ v : PVar7 n (Comp ((m + 5) / 6)) → K, ∀ a, aeval v (sevenMap φ ((m + 5) / 6) a) = 0) ↔
        ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ := by
  refine ⟨card_pvar7 _, totalDegree_sevenMap φ _, det_sevenMap φ _, ?_, fun K _ _ => ⟨?_, ?_⟩⟩
  · have : ((6 * ((m + 5) / 6)).factorial : ℤ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    positivity
  · rintro ⟨v, hv⟩
    exact sat_of_zero7 φ _ (by omega) v hv
  · rintro ⟨σ, hσ⟩
    exact zero_of_sat7 φ _ σ hσ

end Formula

end KellerZero.Seven
