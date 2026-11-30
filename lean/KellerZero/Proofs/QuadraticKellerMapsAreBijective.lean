import KellerZero.Open
import KellerZero.Proofs.QuadraticKellerMapsAreInjective
import KellerZero.Proofs.WitnessIsSound
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Nat.Prime.Infinite

/-!
# O5: a map of degree at most two with constant Jacobian determinant is a bijection

Wang's theorem (1980) for `F : Fin N → MvPolynomial (Fin N) ℚ`.

Injectivity is already proved in `Proofs/QuadraticKellerMapsAreInjective.lean`.
For surjectivity at a target `y : Fin N → ℚ`:
1. Wang's midpoint argument shows that any quadratic polynomial map with invertible Jacobian
   everywhere over any field `K` with `2 ≠ 0` is injective.
2. Clearing denominators in `F(x) - y` produces an integer quadratic map `G` whose Jacobian
   determinant is a nonzero integer constant `D`.
3. For a prime `p > max 2 |D|`, the reduction of `G` modulo `p` is an injective self-map of the
   finite set `(ZMod p)^N`, hence surjective, giving a root `a` modulo `p` with `det JG(a) ≠ 0`.
4. By `KellerZero.Proofs.Hensel.exists_root_of_mod_p` (O7), `G` has a zero `x` in
   `(AlgebraicClosure ℚ)^N`, which satisfies `F(x) = y`.
5. Every `ℚ`-automorphism `σ` of `AlgebraicClosure ℚ` maps `x` to another solution of `F(·) = y`;
   by injectivity of `F` over `AlgebraicClosure ℚ`, `σ(x) = x`, so every coordinate of `x` lies
   in `ℚ`.
-/

namespace KellerZero.Proofs.QuadraticBijective

open MvPolynomial

/-- The line `s ↦ c + s h` over a field `K`. -/
noncomputable def line {N : ℕ} {K : Type*} [Field K] (c h : Fin N → K) (j : Fin N) :
    Polynomial K :=
  Polynomial.C (c j) + Polynomial.C (h j) * Polynomial.X

theorem natDegree_line_le {N : ℕ} {K : Type*} [Field K] (c h : Fin N → K) (j : Fin N) :
    (line c h j).natDegree ≤ 1 := by
  unfold line
  compute_degree

theorem eval_aeval_line {N : ℕ} {K : Type*} [Field K] (c h : Fin N → K) (s : K)
    (p : MvPolynomial (Fin N) K) :
    Polynomial.eval s (MvPolynomial.aeval (line c h) p)
      = MvPolynomial.eval (fun j => c j + h j * s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, line]

theorem derivative_aeval_line {N : ℕ} {K : Type*} [Field K] (c h : Fin N → K)
    (p : MvPolynomial (Fin N) K) :
    Polynomial.derivative (MvPolynomial.aeval (line c h) p)
      = ∑ j, Polynomial.C (h j) * MvPolynomial.aeval (line c h) (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, Pi.single_apply]
    have hline : Polynomial.derivative (line c h i) = Polynomial.C (h i) := by
      simp [line]
    rw [hline, Finset.sum_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · simp [mul_comm]

theorem eval_one_sub_eval_neg_one {K : Type*} [Field K] (g : Polynomial K) (hg : g.natDegree ≤ 2) :
    g.eval 1 - g.eval (-1) = 2 * (Polynomial.derivative g).eval 0 := by
  have h := Polynomial.eq_quadratic_of_degree_le_two (Polynomial.natDegree_le_iff_degree_le.mp hg)
  generalize g.coeff 2 = a2 at h
  generalize g.coeff 1 = a1 at h
  generalize g.coeff 0 = a0 at h
  subst h
  simp
  ring

/-- Wang's midpoint injectivity proof over any field `K` with `2 ≠ 0`. -/
theorem quadratic_keller_injective_field {N : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (F : Fin N → MvPolynomial (Fin N) K) (hdeg : ∀ i, (F i).totalDegree ≤ 2)
    (hdet : ∀ c : Fin N → K,
      ((Matrix.of fun i j => MvPolynomial.pderiv j (F i)).map (MvPolynomial.eval c)).det ≠ 0) :
    Function.Injective fun v : Fin N → K => fun i => MvPolynomial.eval v (F i) := by
  intro a b hab
  let c : Fin N → K := fun j => (a j + b j) / 2
  let h : Fin N → K := fun j => (b j - a j) / 2
  have hb : (fun j => c j + h j * 1) = b := by
    funext j
    dsimp [c, h]
    field_simp [h2]
    ring
  have ha : (fun j => c j + h j * (-1)) = a := by
    funext j
    dsimp [c, h]
    field_simp [h2]
    ring
  have hc0 : (fun j => c j + h j * 0) = c := by
    funext j
    simp
  have hrow : ∀ i, ∑ j, MvPolynomial.eval c (MvPolynomial.pderiv j (F i)) * h j = 0 := by
    intro i
    have hnat : (MvPolynomial.aeval (line c h) (F i)).natDegree ≤ 2 * 1 :=
      MvPolynomial.aeval_natDegree_le (F i) (hdeg i) (line c h) (natDegree_line_le c h)
    have hq := eval_one_sub_eval_neg_one _ hnat
    rw [eval_aeval_line, eval_aeval_line, hb, ha, derivative_aeval_line] at hq
    have hi : MvPolynomial.eval a (F i) = MvPolynomial.eval b (F i) := congrFun hab i
    rw [hi, sub_self] at hq
    have hsum : Polynomial.eval 0 (∑ j, Polynomial.C (h j)
        * MvPolynomial.aeval (line c h) (MvPolynomial.pderiv j (F i)))
        = ∑ j, MvPolynomial.eval c (MvPolynomial.pderiv j (F i)) * h j := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_aeval_line, hc0, mul_comm]
    rw [hsum] at hq
    exact (mul_eq_zero.mp hq.symm).resolve_left h2
  have hzero : h = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero (hdet c)
    funext i
    simpa [Matrix.mulVec, dotProduct] using hrow i
  funext j
  have hj := congrFun hzero j
  simp only [h, Pi.zero_apply, div_eq_zero_iff] at hj
  have hsub : b j - a j = 0 := hj.resolve_right h2
  exact (sub_eq_zero.mp hsub).symm

/-- An element of `AlgebraicClosure ℚ` fixed by all `ℚ`-automorphisms lies in `ℚ`. -/
theorem exists_rat_of_fixed (z : AlgebraicClosure ℚ)
    (hfix : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ z = z) :
    ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = z := by
  classical
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let μ : Polynomial ℚ := minpoly ℚ z
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hirr : Irreducible μ := minpoly.irreducible hz
  have hsep : μ.Separable := hirr.separable
  let μ' : Polynomial (AlgebraicClosure ℚ) := μ.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hnodup : μ'.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hne : μ' ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hz)
  have hmem : ∀ r ∈ μ'.roots, r = z := by
    intro r hr
    have hroot : Polynomial.IsRoot μ' r := (Polynomial.mem_roots hne).mp hr
    have haeval : Polynomial.aeval r μ = 0 := by
      simpa [μ', Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hz.isAlgebraic haeval
    exact hσ.symm.trans (hfix σ)
  have hcard : μ'.roots.card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    have hsub : μ'.roots.toFinset ⊆ {z} := fun r hr =>
      Finset.mem_singleton.mpr (hmem r (Multiset.mem_toFinset.mp hr))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsplit : μ'.Splits := IsAlgClosed.splits μ'
  have hdeg_le : μ.natDegree ≤ 1 := by
    have hnat : μ'.natDegree = μ.natDegree := Polynomial.natDegree_map (algebraMap ℚ _)
    rw [← hnat, hsplit.natDegree_eq_card_roots]
    exact hcard
  have hdeg_pos : 0 < μ.natDegree := minpoly.natDegree_pos hz
  have hdeg_eq : μ.natDegree = 1 := by omega
  have hdeg1 : μ.degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hz), hdeg_eq]
    rfl
  have hform : μ = Polynomial.X + Polynomial.C (μ.coeff 0) := by
    have h := Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
    rw [(minpoly.monic hz).leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have haev : Polynomial.aeval z μ = 0 := minpoly.aeval ℚ z
  rw [hform, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  refine ⟨-μ.coeff 0, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left haev).symm

/-- `MvPolynomial.map` never increases `totalDegree`. -/
theorem totalDegree_map_le_of_hom {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin N) R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  exact Finset.le_sup (f := fun s => s.sum fun _ e => e) (MvPolynomial.support_map_subset f p hs)

/-- An injective ring homomorphism preserves `totalDegree`. -/
theorem totalDegree_map_eq_of_injective {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial (Fin N) R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_map_le_of_hom f p) ?_
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  refine Finset.le_sup (f := fun s : Fin N →₀ ℕ => s.sum fun _ e => e) ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  intro h0
  exact (MvPolynomial.mem_support_iff.mp hs) (hf (h0.trans (map_zero f).symm))

/-- Compatibility of `pderiv` with `MvPolynomial.map`. -/
theorem map_pderiv {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (j : Fin N) (p : MvPolynomial (Fin N) R) :
    MvPolynomial.map f (MvPolynomial.pderiv j p) = MvPolynomial.pderiv j (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add, hp, Pi.single_apply]
    by_cases hji : i = j
    · simp [hji]
    · simp [hji]

/-- Compatibility of `aeval` over an algebra with `MvPolynomial.map (algebraMap ℚ K)`. -/
theorem eval_map_algebraMap {N : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (x : Fin N → K) (p : MvPolynomial (Fin N) ℚ) :
    MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ K) p) = MvPolynomial.aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Compatibility of `eval` on `MvPolynomial.map (Int.castRingHom R)` with `aeval`. -/
theorem eval_map_intCast {N : ℕ} {R : Type*} [CommRing R]
    (x : Fin N → R) (p : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom R) p) = MvPolynomial.aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end KellerZero.Proofs.QuadraticBijective

open KellerZero.Proofs.QuadraticBijective in
theorem KellerZero.Proofs.QuadraticKellerMapsAreBijective :
    KellerZero.Open.QuadraticKellerMapsAreBijective := by
  intro N F hdeg hunit
  refine ⟨KellerZero.Proofs.QuadraticKellerMapsAreInjective N F hdeg hunit, ?_⟩
  intro y
  obtain ⟨c0, hc0_unit, hdetF⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  have hc0 : c0 ≠ 0 := hc0_unit.ne_zero
  -- Shift by `y`
  let H : Fin N → MvPolynomial (Fin N) ℚ := fun i => F i - MvPolynomial.C (y i)
  have hdegH : ∀ i, (H i).totalDegree ≤ 2 := by
    intro i
    dsimp [H]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [hdeg i]
  have hpderivH : ∀ i j, MvPolynomial.pderiv j (H i) = MvPolynomial.pderiv j (F i) := by
    intro i j
    simp [H]
  -- Clear denominators of `H`
  let M : ℕ := ∏ i : Fin N, ∏ d ∈ (H i).support, ((H i).coeff d).den
  have hMpos : 0 < M :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun d _ => ((H i).coeff d).pos
  have hMne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMpos)
  have hMdvd : ∀ i, ∀ d ∈ (H i).support, ((H i).coeff d).den ∣ M := by
    intro i d hd
    exact dvd_trans (Finset.dvd_prod_of_mem (fun e => ((H i).coeff e).den) hd)
      (Finset.dvd_prod_of_mem (fun k => ∏ e ∈ (H k).support, ((H k).coeff e).den)
        (Finset.mem_univ i))
  choose G hG using fun i => KellerZero.Proofs.Hensel.exists_int_poly_of_dvd (H i) M (hMdvd i)
  have hdegG : ∀ i, (G i).totalDegree ≤ 2 := by
    intro i
    have hmap_deg : (MvPolynomial.map (Int.castRingHom ℚ) (G i)).totalDegree = (G i).totalDegree :=
      totalDegree_map_eq_of_injective Int.cast_injective (G i)
    rw [← hmap_deg, hG i]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hdegH i
  -- Compute the Jacobian determinant of `G`
  have hdetG_map : MvPolynomial.map (Int.castRingHom ℚ)
      (Matrix.of fun i j => MvPolynomial.pderiv j (G i)).det
      = MvPolynomial.C ((M : ℚ) ^ N * c0) := by
    rw [RingHom.map_det]
    have hmat : (MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix
        (Matrix.of fun i j => MvPolynomial.pderiv j (G i))
        = (MvPolynomial.C (M : ℚ) : MvPolynomial (Fin N) ℚ) •
            (Matrix.of fun i j => MvPolynomial.pderiv j (F i)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [map_pderiv, hG i, MvPolynomial.pderiv_C_mul, hpderivH i j]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hdetF, ← map_pow, ← map_mul]
  let D : ℤ := (Matrix.of fun i j => MvPolynomial.pderiv j (G i)).det.coeff 0
  have hDq : (D : ℚ) = (M : ℚ) ^ N * c0 := by
    have h := congrArg (fun p => p.coeff 0) hdetG_map
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C, ↓reduceIte, eq_intCast] at h
    exact h
  have hDne : D ≠ 0 := by
    intro h0
    have hq0 : (M : ℚ) ^ N * c0 = 0 := by rw [← hDq, h0]; simp
    exact mul_ne_zero (pow_ne_zero N hMne) hc0 hq0
  have hdetG : (Matrix.of fun i j => MvPolynomial.pderiv j (G i)).det = MvPolynomial.C D := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hdetG_map, MvPolynomial.map_C]
    simp [hDq, eq_intCast]
  -- Choose an odd prime `p` not dividing `D`
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (D.natAbs + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hDp : (D : ZMod p) ≠ 0 := by
    intro hDz
    have hdvd : (p : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hDz
    have hdvd_nat : p ∣ D.natAbs := Int.natCast_dvd.mp hdvd
    have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hDne
    have hle : p ≤ D.natAbs := Nat.le_of_dvd hpos hdvd_nat
    omega
  -- Reduce `G` modulo `p` and obtain a root `a : Fin N → ZMod p`
  let Gp : Fin N → MvPolynomial (Fin N) (ZMod p) :=
    fun i => MvPolynomial.map (Int.castRingHom (ZMod p)) (G i)
  have hdegGp : ∀ i, (Gp i).totalDegree ≤ 2 := fun i =>
    (totalDegree_map_le_of_hom _ _).trans (hdegG i)
  have hdetGp : ∀ c : Fin N → ZMod p,
      ((Matrix.of fun i j => MvPolynomial.pderiv j (Gp i)).map (MvPolynomial.eval c)).det ≠ 0 := by
    intro c
    have h1 := RingHom.map_det (MvPolynomial.eval c)
      (Matrix.of fun i j => MvPolynomial.pderiv j (Gp i))
    have h2 := RingHom.map_det (MvPolynomial.map (Int.castRingHom (ZMod p)))
      (Matrix.of fun i j => MvPolynomial.pderiv j (G i))
    have hmat : (Matrix.of fun i j => MvPolynomial.pderiv j (Gp i))
        = (MvPolynomial.map (Int.castRingHom (ZMod p))).mapMatrix
            (Matrix.of fun i j => MvPolynomial.pderiv j (G i)) := by
      ext i j
      simp [Gp, map_pderiv]
    change ((MvPolynomial.eval c).mapMatrix
      (Matrix.of fun i j => MvPolynomial.pderiv j (Gp i))).det ≠ 0
    rw [← h1, hmat, ← h2, hdetG]
    simpa [MvPolynomial.map_C, eq_intCast] using hDp
  have hinj_p : Function.Injective fun v : Fin N → ZMod p => fun i => MvPolynomial.eval v (Gp i) :=
    quadratic_keller_injective_field h2p Gp hdegGp hdetGp
  have hsurj_p : Function.Surjective fun v : Fin N → ZMod p => fun i => MvPolynomial.eval v (Gp i) :=
    Finite.injective_iff_surjective.mp hinj_p
  obtain ⟨a, ha⟩ := hsurj_p 0
  have ha_zero : ∀ i, MvPolynomial.aeval a (G i) = 0 := by
    intro i
    have hi : MvPolynomial.eval a (Gp i) = 0 := congrFun ha i
    rwa [eval_map_intCast] at hi
  have ha_det : (Matrix.of fun i j => MvPolynomial.aeval a (MvPolynomial.pderiv j (G i))).det ≠ 0 := by
    have hmat : (Matrix.of fun i j => MvPolynomial.aeval a (MvPolynomial.pderiv j (G i)))
        = (Matrix.of fun i j => MvPolynomial.pderiv j (Gp i)).map (MvPolynomial.eval a) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, Gp]
      rw [← map_pderiv, eval_map_intCast]
    rw [hmat]
    exact hdetGp a
  -- Lift `a` to a root `x : Fin N → AlgebraicClosure ℚ` using O7's Hensel + Nullstellensatz engine
  obtain ⟨x, hxG⟩ := KellerZero.Proofs.Hensel.exists_root_of_mod_p (K := AlgebraicClosure ℚ)
    G a ha_zero ha_det
  have hxF : ∀ i, MvPolynomial.aeval x (F i) = algebraMap ℚ (AlgebraicClosure ℚ) (y i) := by
    intro i
    have h1 := hxG i
    rw [← KellerZero.Proofs.Hensel.aeval_map_intCast, hG i, map_mul, MvPolynomial.aeval_C] at h1
    have hMalg : algebraMap ℚ (AlgebraicClosure ℚ) (M : ℚ) ≠ 0 := by
      simpa using hMne
    have hH0 : MvPolynomial.aeval x (H i) = 0 := (mul_eq_zero.mp h1).resolve_left hMalg
    simp only [H, map_sub, MvPolynomial.aeval_C, sub_eq_zero] at hH0
    exact hH0
  -- Show `x` is fixed by every `ℚ`-automorphism of `AlgebraicClosure ℚ`
  let FK : Fin N → MvPolynomial (Fin N) (AlgebraicClosure ℚ) :=
    fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i)
  have hdegFK : ∀ i, (FK i).totalDegree ≤ 2 := fun i =>
    (totalDegree_map_le_of_hom _ _).trans (hdeg i)
  have hdetFK : ∀ c : Fin N → AlgebraicClosure ℚ,
      ((Matrix.of fun i j => MvPolynomial.pderiv j (FK i)).map (MvPolynomial.eval c)).det ≠ 0 := by
    intro c
    have h1 := RingHom.map_det (MvPolynomial.eval c)
      (Matrix.of fun i j => MvPolynomial.pderiv j (FK i))
    have h2 := RingHom.map_det (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)))
      (Matrix.of fun i j => MvPolynomial.pderiv j (F i))
    have hmat : (Matrix.of fun i j => MvPolynomial.pderiv j (FK i))
        = (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))).mapMatrix
            (Matrix.of fun i j => MvPolynomial.pderiv j (F i)) := by
      ext i j
      simp [FK, map_pderiv]
    change ((MvPolynomial.eval c).mapMatrix
      (Matrix.of fun i j => MvPolynomial.pderiv j (FK i))).det ≠ 0
    rw [← h1, hmat, ← h2, hdetF]
    simpa [MvPolynomial.map_C] using hc0
  have hinj_K : Function.Injective fun v : Fin N → AlgebraicClosure ℚ =>
      fun i => MvPolynomial.eval v (FK i) :=
    quadratic_keller_injective_field two_ne_zero FK hdegFK hdetFK
  have hx_fixed : ∀ j, ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ (x j) = x j := by
    intro j σ
    have hσx : (fun i => MvPolynomial.eval (σ ∘ x) (FK i)) = (fun i => MvPolynomial.eval x (FK i)) := by
      funext i
      rw [eval_map_algebraMap, eval_map_algebraMap]
      have hcomm : MvPolynomial.aeval (σ ∘ x) (F i) = σ (MvPolynomial.aeval x (F i)) := by
        induction F i using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p k hp => simp [hp]
      rw [hcomm, hxF i, AlgEquiv.commutes]
    exact congrFun (hinj_K hσx) j
  -- Descend `x` to `v : Fin N → ℚ`
  choose v hv using fun j => exists_rat_of_fixed (x j) (hx_fixed j)
  refine ⟨v, ?_⟩
  funext i
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  have heval_comm : algebraMap ℚ (AlgebraicClosure ℚ) (MvPolynomial.eval v (F i))
      = MvPolynomial.aeval x (F i) := by
    induction F i using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, hp, hv k]
  rw [heval_comm, hxF i]
