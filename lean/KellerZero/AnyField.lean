import KellerZero.CubicReduction
import KellerZero.Certificates
import Mathlib.Algebra.Field.ZMod

/-!
# The reduction over every field in which 2 and 3 are not zero

The theorems of `Gadget`, `Reduction` and `CubicReduction` are stated for fields of
characteristic zero. Nothing in them needs that: the certificates of `Certificates` are
identities with integer coefficients whose right-hand sides are `24`, `12` and `48` times the
conclusion, so they work over every field in which `2` and `3` are not zero.

* `exists_zero_cubicReduction_iff`: over such a field, the map of degree three has a zero
  exactly when the formula is satisfiable;
* `keller_zero_mod_p`: for every prime `p ≥ 5`, the map reduced modulo `p` has Jacobian
  determinant a nonzero constant of `ZMod p`, and it has a zero in `ZMod p` exactly when the
  formula is satisfiable.

So "does this map of degree three with constant nonzero Jacobian determinant have a zero modulo
5?" is NP-hard. It is in NP for the plainest reason, a zero is a list of numbers below 5, so it
is NP-complete with no hypothesis, and P = NP exactly when it is in P.
-/

namespace KellerZero.AnyField

open MvPolynomial KellerZero

variable {K : Type*} [Field K]

theorem four_ne_zero' (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem twentyfour_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (24 : K) ≠ 0 := by
  have : (24 : K) = 2 * (4 * 3) := by norm_num
  rw [this]
  exact mul_ne_zero h2 (mul_ne_zero (four_ne_zero' h2) h3)

/-- The zeros of `H` are the same three points over every field in which 2 and 3 are not
zero. -/
theorem H_eq_zero_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (v : K × K × K) :
    H v = (0, 0, 0) ↔
      v = (0, 0, -1 / 4) ∨ v = (1, -3 / 2, 13 / 2) ∨ v = (-1, 3 / 2, 13 / 2) := by
  have h4 := four_ne_zero' h2
  obtain ⟨x, y, z⟩ := v
  constructor
  · intro h
    simp only [H, Prod.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := zeros_of_H h2 h3 x y z h.1 h.2.1 h.2.2
    have hy' : y = -3 * x / 2 := by field_simp; linear_combination hy
    have hz' : z = (27 * x ^ 2 - 1) / 4 := by field_simp; linear_combination hz
    have hcases : x = 0 ∨ x = 1 ∨ x = -1 := by
      have : x * ((x - 1) * (x + 1)) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · rcases mul_eq_zero.mp h1 with ha | hb
        · exact Or.inr (Or.inl (sub_eq_zero.mp ha))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
    rcases hcases with rfl | rfl | rfl
    · left
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simpa using hy'
      · rw [hz']; norm_num
    · right; left
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [hy']; norm_num
      · rw [hz']; field_simp; ring
    · right; right
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [hy']; norm_num
      · rw [hz']; field_simp; ring
  · rintro (h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
      simp only [H, P, Q, R, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The target `(7, 24, 8)` is not a value of `H`. -/
theorem H_ne_target (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (v : K × K × K) : H v ≠ (7, 24, 8) := by
  obtain ⟨x, y, z⟩ := v
  intro h
  simp only [H, Prod.mk.injEq] at h
  have c := target_certificate x y z
  rw [h.1, h.2.1, h.2.2] at c
  simp only [sub_self, mul_zero, add_zero] at c
  exact twentyfour_ne_zero h2 h3 c.symm

variable {n m : ℕ}

theorem H_encode (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin n → Bool) (i : Fin n) :
    H (encode (K := K) σ i) = (0, 0, 0) := by
  apply (H_eq_zero_iff h2 h3 _).mpr
  cases h : σ i <;> simp [encode, h]

theorem decode_encode (σ : Fin n → Bool) : decode (encode (K := K) σ) = σ := by
  funext i
  cases h : σ i <;> simp [decode, encode, h]

theorem value_eq (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {w : Fin n → K × K × K}
    (hw : ∀ i, H (w i) = (0, 0, 0)) (l : Literal n) :
    (l.Holds (decode w) → l.value w = 1) ∧ (¬ l.Holds (decode w) → l.value w = 0) := by
  have hpt := (H_eq_zero_iff h2 h3 (w l.var)).mp (hw l.var)
  cases hl : l.positive <;>
    rcases hpt with h | h | h <;> simp [Literal.value, Literal.Holds, decode, hl, h]

theorem clauseValue_of_holds (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {w : Fin n → K × K × K}
    (hw : ∀ i, H (w i) = (0, 0, 0)) (c : Clause n) (h : ∃ k, (c k).Holds (decode w)) :
    clauseValue c w = 1 := by
  obtain ⟨k, hk⟩ := h
  have hk1 : (1 : K) - (c k).value w = 0 := by rw [(value_eq h2 h3 hw (c k)).1 hk, sub_self]
  have hprod : ∏ k', ((1 : K) - (c k').value w) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk1
  simp [clauseValue, hprod]

theorem clauseValue_of_not_holds (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {w : Fin n → K × K × K}
    (hw : ∀ i, H (w i) = (0, 0, 0)) (c : Clause n) (h : ¬ ∃ k, (c k).Holds (decode w)) :
    clauseValue c w = 0 := by
  have : ∀ k, (1 : K) - (c k).value w = 1 := by
    intro k
    rw [(value_eq h2 h3 hw (c k)).2 (fun hk => h ⟨k, hk⟩), sub_zero]
  simp [clauseValue, this]

/-- Stambler's system of equations has a solution exactly when the formula is satisfiable, over
every field in which 2 and 3 are not zero. -/
theorem exists_zero_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (φ : Fin m → Clause n) :
    (∃ (w : Fin n → K × K × K) (v : Fin m → K × K × K), IsZero φ w v) ↔
      ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ := by
  constructor
  · rintro ⟨w, v, hw, hv⟩
    refine ⟨decode w, fun j => ?_⟩
    by_contra hno
    have := hv j
    rw [clauseValue_of_not_holds h2 h3 hw (φ j) hno] at this
    exact H_ne_target h2 h3 (v j) (by simpa using this)
  · rintro ⟨σ, hσ⟩
    refine ⟨encode σ, fun _ => (0, 0, -1 / 4), H_encode h2 h3 σ, fun j => ?_⟩
    rw [clauseValue_of_holds h2 h3 (H_encode h2 h3 σ) (φ j) (by rw [decode_encode]; exact hσ j)]
    simpa using (H_eq_zero_iff h2 h3 ((0 : K), (0 : K), (-1 / 4 : K))).mpr (Or.inl rfl)

theorem exists_zero_reductionMap_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (φ : Fin m → Clause n) :
    (∃ u : Var n m → K, ∀ a, aeval u (reductionMap φ a) = 0) ↔
      ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ := by
  rw [← exists_zero_iff h2 h3 φ]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, _, (reductionMap_eq_zero_iff φ u).mp hu⟩
  · rintro ⟨w, v, h⟩
    refine ⟨glue w v, (reductionMap_eq_zero_iff φ (glue w v)).mpr ?_⟩
    simpa [block_glue] using h

/-- The map of degree three has a zero exactly when the formula is satisfiable, over every field
in which 2 and 3 are not zero. -/
theorem exists_zero_cubicReduction_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (φ : Fin m → Clause n) :
    (∃ v : Var3 n m → K, ∀ a, aeval v (cubicReduction φ a) = 0) ↔
      ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ := by
  rw [← exists_zero_reductionMap_iff h2 h3 φ]
  constructor
  · rintro ⟨v, hv⟩
    have hsplit : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
    rw [hsplit] at hv
    exact ⟨v ∘ Sum.inl, ((aeval_wireExt_eq_zero_iff (reductionMap φ) (wire φ) (carry φ)
      (constantCoeff_carry φ) _ _).mp hv).1⟩
  · rintro ⟨u, hu⟩
    exact ⟨Sum.elim u (wireValues φ u), (aeval_wireExt_eq_zero_iff (reductionMap φ) (wire φ)
      (carry φ) (constantCoeff_carry φ) _ _).mpr ⟨hu, aeval_wire_wireValues φ u⟩⟩

end KellerZero.AnyField

namespace KellerZero

open MvPolynomial

theorem totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial σ R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset f q)

theorem natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hkp : k < p) :
    ((k : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hk h) (by omega)

/-- **The zero problem modulo a prime.** For every 3CNF formula `φ` with `n` variables and `m`
clauses and every prime `p ≥ 5`, the map `cubicReduction φ` reduced modulo `p` is a map of
`10 n + 13 m` polynomials of degree at most three over `ZMod p` whose Jacobian determinant is
a nonzero constant, and it has a zero in `ZMod p` exactly when `φ` is satisfiable. -/
theorem keller_zero_mod_p {n m : ℕ} (φ : Fin m → Clause n) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (∀ a, (map (Int.castRingHom (ZMod p)) (cubicReduction φ a)).totalDegree ≤ 3) ∧
    (Matrix.of fun a b => pderiv b (map (Int.castRingHom (ZMod p)) (cubicReduction φ a))).det
      = C (((-3456 : ℤ) ^ (n + m) : ℤ) : ZMod p) ∧
    ((((-3456 : ℤ) ^ (n + m) : ℤ) : ZMod p) ≠ 0) ∧
    ((∃ v : Var3 n m → ZMod p, ∀ a, eval v (map (Int.castRingHom (ZMod p)) (cubicReduction φ a)) = 0)
      ↔ ∃ σ : Fin n → Bool, ∀ j, ∃ k, (φ j k).Holds σ) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) 2 (by norm_num) (by omega)
    simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) 3 (by norm_num) (by omega)
    simpa using this
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · exact (totalDegree_map_le' _ _).trans (totalDegree_cubicReduction φ a)
  · have hmat : (Matrix.of fun a b => pderiv b (map (Int.castRingHom (ZMod p)) (cubicReduction φ a)))
        = (map (Int.castRingHom (ZMod p)) : MvPolynomial (Var3 n m) ℤ →+* _).mapMatrix
          (Matrix.of fun a b => pderiv b (cubicReduction φ a)) := by
      refine Matrix.ext fun a b => ?_
      simp [pderiv_map]
    rw [hmat, ← RingHom.map_det, det_cubicReduction, map_C]
    rfl
  · have h3456 : ((-3456 : ℤ) : ZMod p) ≠ 0 := by
      have : ((-3456 : ℤ) : ZMod p) = -(2 ^ 7 * 3 ^ 3) := by push_cast; norm_num
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
    push_cast
    exact pow_ne_zero _ (by simpa using h3456)
  · rw [← AnyField.exists_zero_cubicReduction_iff h2 h3 φ]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, fun a => by rw [← hv a, eval_map]; rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, fun a => by rw [eval_map, ← hv a]; rfl⟩

end KellerZero
