module

public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.WorkedExamples
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Basic

import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Mazur's Rational Torsion Theorem for Elliptic Curves over `ℚ`

This module formalizes the group-theoretic classification predicate `IsMazurTorsionGroup` for the
fifteen finite abelian groups appearing in Mazur's theorem, declares Mazur's rational torsion
theorem for elliptic curves over `ℚ` as a canonical `megatheorem`, derives its standard
corollaries (including the transfer to `PointGroup W.toAbelianVariety`, cardinality bounds, and
element-order bounds), and proves (under standard Lean axioms) base-case witnesses and
hypothesis-sharpness counterexamples showing that none of the three hypotheses (base field `ℚ`,
not finite field or algebraic closure, and dimension `1`) can be dropped.

## Main definitions

* `PaperLib.AlgebraicGeometry.AbelianVariety.mazurCyclicOrders`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.mazurBicyclicHalves`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.mazurAllowedCards`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup`: definitions of the cyclic
  orders `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}`, bicyclic half-orders `{1, 2, 3, 4}`, allowed
  cardinalities `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16}`, and the Mazur torsion-group predicate.
* `PaperLib.AlgebraicGeometry.AbelianVariety.curveX3SubXAddOneTorsionAddEquiv`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.congruentNumberCurve`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.congruentNumberCurveTorsionAddEquiv`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.f11Order11Curve`: explicit elliptic curves and
  rational torsion equivalences used for base-case and sharpness witnesses.

## Main results

* `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.finite`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.natCard_mem_mazurAllowedCards`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.natCard_le_sixteen`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.addOrderOf_le_twelve`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.addOrderOf_ne_eleven`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.prime_addOrderOf_le_seven`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_nonempty_zmod_addEquiv_prod_zmod`: congruence,
  finiteness, cardinality, element-order, and pairwise-distinctness API proved under standard
  Lean axioms.
* `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion`: Mazur's rational torsion theorem
  (`megatheorem`) asserting that for every elliptic curve `W` over `ℚ`, the rational torsion
  subgroup `AddCommGroup.torsion W.toAffine.Point` satisfies `IsMazurTorsionGroup`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion_corollaries`: bundled
  `@[megatheorem_corollary]` consequences of `mazur_torsion` (transfer to
  `PointGroup W.toAbelianVariety`, finiteness, allowed cardinalities and `≤ 16`, torsion order
  `≤ 12`, no point of order `11`, and prime orders `≤ 7`).
* `PaperLib.AlgebraicGeometry.AbelianVariety.isMazurTorsionGroup_curveX3SubXAddOne`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isMazurTorsionGroup_curve11a3`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.isMazurTorsionGroup_congruentNumberCurve`: base-case
  witnesses proved under standard Lean axioms realizing `ℤ/1ℤ`, `ℤ/5ℤ`, and the non-cyclic
  bicyclic type `ℤ/2ℤ × ℤ/2ℤ` (on `Y^2 = X^3 - X`).
* `PaperLib.AlgebraicGeometry.AbelianVariety.natCard_torsion_f11Order11Curve`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_isMazurTorsionGroup_f11Order11Curve`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.infinite_torsion_algebraicClosure`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.not_isMazurTorsionGroup_algebraicClosure`, and
  `exists_dim_two_rat_abelianVariety_not_isMazurTorsionGroup`: hypothesis-sharpness
  counterexamples proved under standard Lean axioms over `ZMod 11`, over `AlgebraicClosure ℚ`,
  and for a `2`-dimensional abelian variety over `ℚ`.

## References

* B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS **47** (1977), 33–186,
  doi:10.1007/bf02684339.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 106,
  Springer, 1986, doi:10.1007/978-1-4757-1920-8.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, doi:10.1515/9781400881710.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics 201, Springer, 2000, doi:10.1007/978-1-4612-1210-2.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Mazur torsion-group classification predicate and API -/

section MazurTorsionGroup

/-- The eleven orders of cyclic groups appearing in Mazur's classification of rational torsion
subgroups of elliptic curves over `ℚ`: `{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}`. -/
def mazurCyclicOrders : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}

/-- Unfolded formula for `mazurCyclicOrders`. -/
theorem mazurCyclicOrders_def :
    mazurCyclicOrders = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12} := by
  rw [mazurCyclicOrders]

@[simp, grind =]
theorem mem_mazurCyclicOrders {n : ℕ} :
    n ∈ mazurCyclicOrders ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 12 := by
  simp [mazurCyclicOrders]

/-- The four half-orders `m` for bicyclic groups `ℤ/2ℤ × ℤ/2mℤ` appearing in Mazur's
classification: `{1, 2, 3, 4}`. -/
def mazurBicyclicHalves : Finset ℕ :=
  {1, 2, 3, 4}

/-- Unfolded formula for `mazurBicyclicHalves`. -/
theorem mazurBicyclicHalves_def :
    mazurBicyclicHalves = {1, 2, 3, 4} := by
  rw [mazurBicyclicHalves]

@[simp, grind =]
theorem mem_mazurBicyclicHalves {m : ℕ} :
    m ∈ mazurBicyclicHalves ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  simp [mazurBicyclicHalves]

/-- The twelve possible cardinalities of rational torsion subgroups of elliptic curves over `ℚ`:
`{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16}`. -/
def mazurAllowedCards : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16}

/-- Unfolded formula for `mazurAllowedCards`. -/
theorem mazurAllowedCards_def :
    mazurAllowedCards = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16} := by
  rw [mazurAllowedCards]

@[simp, grind =]
theorem mem_mazurAllowedCards {k : ℕ} :
    k ∈ mazurAllowedCards ↔
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 12 ∨ k = 16 := by
  simp [mazurAllowedCards]

/-- An additive commutative group `G` satisfies `IsMazurTorsionGroup G` if it is isomorphic to one
of the eleven cyclic groups `ℤ/nℤ` (`n ∈ {1..10, 12}`) or one of the four bicyclic groups
`ℤ/2ℤ × ℤ/2mℤ` (`m ∈ {1..4}`) from Mazur's classification. -/
def IsMazurTorsionGroup (G : Type*) [AddCommGroup G] : Prop :=
  (∃ n ∈ mazurCyclicOrders, Nonempty (G ≃+ ZMod n)) ∨
    (∃ m ∈ mazurBicyclicHalves, Nonempty (G ≃+ ZMod 2 × ZMod (2 * m)))

/-- Characterization of `IsMazurTorsionGroup G` by isomorphism with one of the 15 Mazur groups. -/
theorem isMazurTorsionGroup_iff (G : Type*) [AddCommGroup G] :
    IsMazurTorsionGroup G ↔
      (∃ n ∈ mazurCyclicOrders, Nonempty (G ≃+ ZMod n)) ∨
        (∃ m ∈ mazurBicyclicHalves, Nonempty (G ≃+ ZMod 2 × ZMod (2 * m))) :=
  Iff.rfl

/-- `IsMazurTorsionGroup` transfers forward along additive group equivalences. -/
theorem IsMazurTorsionGroup.congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hG : IsMazurTorsionGroup G) (e : G ≃+ H) : IsMazurTorsionGroup H := by
  rcases hG with ⟨n, hn, ⟨f⟩⟩ | ⟨m, hm, ⟨f⟩⟩
  · exact Or.inl ⟨n, hn, ⟨e.symm.trans f⟩⟩
  · exact Or.inr ⟨m, hm, ⟨e.symm.trans f⟩⟩

/-- `IsMazurTorsionGroup` is invariant under additive group equivalences. -/
theorem isMazurTorsionGroup_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : IsMazurTorsionGroup G ↔ IsMazurTorsionGroup H :=
  ⟨fun hG ↦ hG.congr e, fun hH ↦ hH.congr e.symm⟩

/-- Every cyclic group `ZMod n` with `n ∈ mazurCyclicOrders` satisfies `IsMazurTorsionGroup`. -/
theorem isMazurTorsionGroup_zmod_of_mem {n : ℕ} (hn : n ∈ mazurCyclicOrders) :
    IsMazurTorsionGroup (ZMod n) :=
  Or.inl ⟨n, hn, ⟨AddEquiv.refl _⟩⟩

/-- Every bicyclic group `ZMod 2 × ZMod (2 * m)` with `m ∈ mazurBicyclicHalves` satisfies
`IsMazurTorsionGroup`. -/
theorem isMazurTorsionGroup_prod_zmod_of_mem {m : ℕ} (hm : m ∈ mazurBicyclicHalves) :
    IsMazurTorsionGroup (ZMod 2 × ZMod (2 * m)) :=
  Or.inr ⟨m, hm, ⟨AddEquiv.refl _⟩⟩

private lemma neZero_of_mem_mazurCyclicOrders {n : ℕ} (hn : n ∈ mazurCyclicOrders) :
    NeZero n := by
  refine ⟨?_⟩
  rw [mem_mazurCyclicOrders] at hn
  omega

private lemma neZero_two_mul_of_mem_mazurBicyclicHalves {m : ℕ}
    (hm : m ∈ mazurBicyclicHalves) : NeZero (2 * m) := by
  refine ⟨?_⟩
  rw [mem_mazurBicyclicHalves] at hm
  omega

/-- Every group satisfying `IsMazurTorsionGroup` is finite. -/
theorem IsMazurTorsionGroup.finite {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) : Finite G := by
  rcases hG with ⟨n, hn, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · have : NeZero n := neZero_of_mem_mazurCyclicOrders hn
    exact Finite.of_equiv (ZMod n) e.symm.toEquiv
  · have : NeZero (2 * m) := neZero_two_mul_of_mem_mazurBicyclicHalves hm
    exact Finite.of_equiv (ZMod 2 × ZMod (2 * m)) e.symm.toEquiv

/-- The cardinality of a group satisfying `IsMazurTorsionGroup` belongs to `mazurAllowedCards`. -/
theorem IsMazurTorsionGroup.natCard_mem_mazurAllowedCards {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) : Nat.card G ∈ mazurAllowedCards := by
  rcases hG with ⟨n, hn, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · have : NeZero n := neZero_of_mem_mazurCyclicOrders hn
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
    rw [mem_mazurCyclicOrders] at hn
    rw [mem_mazurAllowedCards]
    omega
  · have : NeZero (2 * m) := neZero_two_mul_of_mem_mazurBicyclicHalves hm
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    rw [mem_mazurBicyclicHalves] at hm
    rw [mem_mazurAllowedCards]
    omega

/-- Every group satisfying `IsMazurTorsionGroup` has at most `16` elements. -/
theorem IsMazurTorsionGroup.natCard_le_sixteen {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) : Nat.card G ≤ 16 := by
  have hmem := hG.natCard_mem_mazurAllowedCards
  rw [mem_mazurAllowedCards] at hmem
  omega

private lemma two_mul_nsmul_eq_zero_prod_zmod (m : ℕ) (y : ZMod 2 × ZMod (2 * m)) :
    (2 * m) • y = 0 := by
  rcases y with ⟨a, b⟩
  ext
  · change (2 * m) • a = 0
    rw [mul_nsmul]
    have h2 : (2 : ℕ) • a = 0 := by
      fin_cases a <;> decide
    rw [h2, smul_zero]
  · change (2 * m) • b = 0
    rw [nsmul_eq_mul]
    simp

private lemma addOrderOf_dvd_of_isMazurTorsionGroup {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) :
    ∃ n ∈ mazurCyclicOrders, addOrderOf x ∣ n := by
  rcases hG with ⟨n, hn, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · refine ⟨n, hn, ?_⟩
    rw [← e.addOrderOf_eq x]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul]
    simp
  · refine ⟨2 * m, ?_, ?_⟩
    · rw [mem_mazurBicyclicHalves] at hm
      rw [mem_mazurCyclicOrders]
      omega
    · rw [← e.addOrderOf_eq x]
      exact addOrderOf_dvd_of_nsmul_eq_zero (two_mul_nsmul_eq_zero_prod_zmod m (e x))

/-- Every element of a group satisfying `IsMazurTorsionGroup` has additive order at most `12`. -/
theorem IsMazurTorsionGroup.addOrderOf_le_twelve {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) : addOrderOf x ≤ 12 := by
  obtain ⟨n, hn, hdvd⟩ := addOrderOf_dvd_of_isMazurTorsionGroup hG x
  rw [mem_mazurCyclicOrders] at hn
  have hpos : 0 < n := by omega
  have hle : addOrderOf x ≤ n := Nat.le_of_dvd hpos hdvd
  omega

/-- No element of a group satisfying `IsMazurTorsionGroup` has additive order `11`. -/
theorem IsMazurTorsionGroup.addOrderOf_ne_eleven {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) : addOrderOf x ≠ 11 := by
  intro hx
  obtain ⟨n, hn, hdvd⟩ := addOrderOf_dvd_of_isMazurTorsionGroup hG x
  rw [hx] at hdvd
  rw [mem_mazurCyclicOrders] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- Any prime element order in a group satisfying `IsMazurTorsionGroup` is at most `7`. -/
theorem IsMazurTorsionGroup.prime_addOrderOf_le_seven {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) {x : G} {p : ℕ} (hp : p.Prime) (hx : addOrderOf x = p) :
    p ≤ 7 := by
  have hle : p ≤ 12 := hx ▸ hG.addOrderOf_le_twelve x
  have hne : p ≠ 11 := hx ▸ hG.addOrderOf_ne_eleven x
  by_contra hp7
  push Not at hp7
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact hne rfl
  · exact absurd hp (by decide)

/-- No infinite additive commutative group satisfies `IsMazurTorsionGroup`. -/
theorem not_isMazurTorsionGroup_of_infinite {G : Type*} [AddCommGroup G] [Infinite G] :
    ¬ IsMazurTorsionGroup G := by
  intro hG
  have : Finite G := hG.finite
  exact not_finite G

/-- An additive commutative group whose cardinality lies outside `mazurAllowedCards` does not
satisfy `IsMazurTorsionGroup`. -/
theorem not_isMazurTorsionGroup_of_natCard_not_mem {G : Type*} [AddCommGroup G]
    (h : Nat.card G ∉ mazurAllowedCards) : ¬ IsMazurTorsionGroup G :=
  fun hG ↦ h hG.natCard_mem_mazurAllowedCards

/-- No cyclic group `ZMod n` is isomorphic to a bicyclic group `ZMod 2 × ZMod (2 * m)` for `m > 0`,
confirming that the eleven cyclic and four bicyclic groups in Mazur's classification are pairwise
non-isomorphic (yielding exactly `15` distinct isomorphism types). -/
theorem not_nonempty_zmod_addEquiv_prod_zmod (n m : ℕ) (hm : 0 < m) :
    ¬ Nonempty (ZMod n ≃+ ZMod 2 × ZMod (2 * m)) := by
  rintro ⟨e⟩
  have hm0 : NeZero (2 * m) := ⟨by omega⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : Finite ℤ := Finite.of_equiv (ZMod 2 × ZMod (2 * m)) e.symm.toEquiv
    exact not_finite ℤ
  have : NeZero n := ⟨hn0⟩
  have hcard : n = 4 * m := by
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_zmod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at h
    omega
  have hsmul : e ((2 * m) • (1 : ZMod n)) = 0 := by
    rw [map_nsmul]
    exact two_mul_nsmul_eq_zero_prod_zmod m (e 1)
  have hzero : ((2 * m : ℕ) : ZMod n) = 0 := by
    simpa [nsmul_eq_mul] using e.injective (hsmul.trans (map_zero e).symm)
  have hdvd : n ∣ 2 * m := (ZMod.natCast_eq_zero_iff (2 * m) n).mp hzero
  have hle : n ≤ 2 * m := Nat.le_of_dvd (by omega) hdvd
  omega

end MazurTorsionGroup

/-! ### Private (under standard Lean axioms) bridges for torsion subgroups and `PointGroup` -/

section PointGroupBridges

private def addEquivTorsionCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : AddCommGroup.torsion G ≃+ AddCommGroup.torsion H where
  toFun x := ⟨e x.1, e.toAddMonoidHom.isOfFinAddOrder x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.toAddMonoidHom.isOfFinAddOrder y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

private def torsionProdAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    AddCommGroup.torsion (G × H) ≃+ AddCommGroup.torsion G × AddCommGroup.torsion H where
  toFun x :=
    (⟨x.1.1, (AddMonoidHom.fst G H).isOfFinAddOrder x.2⟩,
      ⟨x.1.2, (AddMonoidHom.snd G H).isOfFinAddOrder x.2⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1), isOfFinAddOrder_iff_nsmul_eq_zero.mpr <| by
      obtain ⟨m, hm, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.1.2
      obtain ⟨n, hn, h2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.2.2
      refine ⟨m * n, Nat.mul_pos hm hn, Prod.ext ?_ ?_⟩
      · change (m * n) • y.1.1 = 0
        rw [mul_nsmul, h1, smul_zero]
      · change (m * n) • y.2.1 = 0
        rw [mul_comm, mul_nsmul, h2, smul_zero]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private noncomputable def toAbelianVarietyPointGroupAddEquiv
    {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    PointGroup W.toAbelianVariety (𝟙_ (Over (Spec (.of K)))) ≃+ W.toAffine.Point := by
  let e1 : (𝟙_ (Over (Spec (.of K))) ⟶ W.toAbelianVariety.toOver) ≃*
      (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver) :=
    { toFun := fun x ↦ x ≫ eqToHom W.toAbelianVariety_toOver
      invFun := fun y ↦ y ≫ eqToHom W.toAbelianVariety_toOver.symm
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ MonObj.mul_comp x y (eqToHom W.toAbelianVariety_toOver) }
  let e2 : (𝟙_ (Over (Spec (.of K))) ⟶ W.toAbelianVariety.toOver) ≃*
      Multiplicative W.toAffine.Point :=
    e1.trans W.projModelPointsMulEquiv
  exact
    { toFun := fun x ↦ (e2 (PointGroup.toPoint x)).toAdd
      invFun := fun P ↦ PointGroup.ofPoint (e2.symm (Multiplicative.ofAdd P))
      left_inv := fun x ↦ PointGroup.ext (by simp)
      right_inv := fun P ↦ by simp
      map_add' := fun x y ↦ by
        rw [PointGroup.toPoint_add, map_mul, toAdd_mul] }

private noncomputable def pointGroupProdAddEquiv {K : Type*} [Field K]
    (A B : AbelianVariety K) (Z : Over (Spec (.of K))) :
    PointGroup (A.prod B) Z ≃+ PointGroup A Z × PointGroup B Z where
  toFun x := (PointGroup.map (prod.fst A B) Z x, PointGroup.map (prod.snd A B) Z x)
  invFun y :=
    PointGroup.ofPoint
      (CartesianMonoidalCategory.lift (PointGroup.toPoint y.1) (PointGroup.toPoint y.2) ≫
        eqToHom (prod_toOver A B).symm)
  left_inv x := by
    apply PointGroup.ext
    rw [PointGroup.toPoint_ofPoint, PointGroup.toPoint_map, PointGroup.toPoint_map,
      prod.toOverHom_fst, prod.toOverHom_snd]
    rw [← cancel_mono (eqToHom (prod_toOver A B))]
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  right_inv y := by
    refine Prod.ext (PointGroup.ext ?_) (PointGroup.ext ?_)
    · rw [PointGroup.toPoint_map, PointGroup.toPoint_ofPoint, prod.toOverHom_fst,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        CartesianMonoidalCategory.lift_fst]
    · rw [PointGroup.toPoint_map, PointGroup.toPoint_ofPoint, prod.toOverHom_snd,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        CartesianMonoidalCategory.lift_snd]
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

end PointGroupBridges

/-! ### Mazur's rational torsion theorem (`megatheorem`) and corollaries -/

section MazurTorsion

/-- **Mazur's rational torsion theorem** (B. Mazur, *Modular curves and the Eisenstein ideal*,
*Publ. Math. IHÉS* **47** (1977), 33–186, Theorem 8; J. H. Silverman, *The Arithmetic of Elliptic
Curves*, GTM 106, Springer, 1986, Theorem VIII.7.5): for every elliptic curve `W` over `ℚ`, the
rational torsion subgroup `W(ℚ)_tors` is isomorphic to one of the 15 finite abelian groups `ℤ/nℤ`
(`n ∈ {1..10, 12}`) or `ℤ/2ℤ × ℤ/2mℤ` (`m ∈ {1..4}`).

Recorded as a canonical missing-pillar `megatheorem`: its proof requires the arithmetic geometry
of modular curves `X_0(N)` and `X_1(N)`, Néron models of modular Jacobians `J_0(N)`, the
Eisenstein ideal, and formal immersion criteria beyond current Mathlib/TauCeti foundations. -/
theorem mazur_torsion (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    IsMazurTorsionGroup (AddCommGroup.torsion W.toAffine.Point)

/-- Bundled `@[megatheorem_corollary]` consequences of `mazur_torsion` for an elliptic curve `W`
over `ℚ`:
1. transport of `IsMazurTorsionGroup` to the `ℚ`-point group of `W.toAbelianVariety`;
2. finiteness of `W(ℚ)_tors`, allowed cardinality in `mazurAllowedCards`, and `|W(ℚ)_tors| ≤ 16`;
3. every torsion point has order `≤ 12` and no rational point has order `11`;
4. every prime order of a rational point satisfies `p ≤ 7` (no point of prime order `p ≥ 11`). -/
@[megatheorem_corollary]
theorem mazur_torsion_corollaries (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    IsMazurTorsionGroup
      (AddCommGroup.torsion (PointGroup W.toAbelianVariety (𝟙_ (Over (Spec (.of ℚ)))))) ∧
    Finite (AddCommGroup.torsion W.toAffine.Point) ∧
    Nat.card (AddCommGroup.torsion W.toAffine.Point) ∈ mazurAllowedCards ∧
    Nat.card (AddCommGroup.torsion W.toAffine.Point) ≤ 16 ∧
    (∀ {P : W.toAffine.Point}, IsOfFinAddOrder P → addOrderOf P ≤ 12) ∧
    (∀ P : W.toAffine.Point, addOrderOf P ≠ 11) ∧
    (∀ {P : W.toAffine.Point} {p : ℕ}, p.Prime → addOrderOf P = p → p ≤ 7) ∧
    (∀ {p : ℕ}, p.Prime → 11 ≤ p → ¬ ∃ P : W.toAffine.Point, addOrderOf P = p) := by
  have hm := mazur_torsion W
  have hprime : ∀ {P : W.toAffine.Point} {p : ℕ}, p.Prime → addOrderOf P = p → p ≤ 7 := by
    intro P p hp hP
    have hfin : IsOfFinAddOrder P := addOrderOf_pos_iff.mp (hP ▸ hp.pos)
    exact hm.prime_addOrderOf_le_seven (x := ⟨P, hfin⟩) hp
      ((AddSubgroup.addOrderOf_coe ⟨P, hfin⟩).symm.trans hP)
  refine ⟨hm.congr (addEquivTorsionCongr (toAbelianVarietyPointGroupAddEquiv W)).symm,
    hm.finite, hm.natCard_mem_mazurAllowedCards, hm.natCard_le_sixteen, ?_, ?_, hprime, ?_⟩
  · intro P hP
    have h := hm.addOrderOf_le_twelve ⟨P, hP⟩
    rwa [← AddSubgroup.addOrderOf_coe ⟨P, hP⟩] at h
  · intro P hP
    have hfin : IsOfFinAddOrder P := addOrderOf_pos_iff.mp (by omega)
    have hne := hm.addOrderOf_ne_eleven ⟨P, hfin⟩
    rw [← AddSubgroup.addOrderOf_coe ⟨P, hfin⟩] at hne
    exact hne hP
  · rintro p hp hp11 ⟨P, hP⟩
    have hle : p ≤ 7 := hprime hp hP
    omega

end MazurTorsion

/-! ### Base-case witnesses (under standard Lean axioms) -/

section BaseCases

/-- Explicit additive equivalence (under standard Lean axioms) identifying the rational torsion
subgroup of `Y^2 = X^3 - X + 1` over `ℚ` with `ZMod 1`. -/
noncomputable def curveX3SubXAddOneTorsionAddEquiv :
    AddCommGroup.torsion
      (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point ≃+ ZMod 1 where
  toFun _ := 0
  invFun _ := 0
  left_inv x := by
    have hx : x.1 = 0 :=
      AddSubgroup.mem_bot.mp (TauCeti.WorkedExamples.torsion_curveX3SubXAddOne_eq_bot ▸ x.2)
    exact Subtype.ext hx.symm
  right_inv y := Subsingleton.elim _ y
  map_add' _ _ := Subsingleton.elim _ _

@[simp]
theorem curveX3SubXAddOneTorsionAddEquiv_apply
    (x : AddCommGroup.torsion
      (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point) :
    curveX3SubXAddOneTorsionAddEquiv x = 0 := by
  rfl

@[simp]
theorem curveX3SubXAddOneTorsionAddEquiv_symm_apply (y : ZMod 1) :
    curveX3SubXAddOneTorsionAddEquiv.symm y = 0 := by
  rfl

/-- Base case (`ℤ/1ℤ`, under standard Lean axioms): the elliptic curve `Y^2 = X^3 - X + 1` over
`ℚ` has trivial rational torsion subgroup, hence satisfies `IsMazurTorsionGroup`. -/
theorem isMazurTorsionGroup_curveX3SubXAddOne :
    IsMazurTorsionGroup
      (AddCommGroup.torsion
        (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point) :=
  Or.inl ⟨1, by decide, ⟨curveX3SubXAddOneTorsionAddEquiv⟩⟩

/-- Base case (`ℤ/5ℤ`, under standard Lean axioms): the elliptic curve `11a3` (`Y^2 + Y = X^3 -
X^2`) over `ℚ` has rational torsion subgroup isomorphic to `ℤ/5ℤ`, hence satisfies
`IsMazurTorsionGroup`. -/
theorem isMazurTorsionGroup_curve11a3 :
    IsMazurTorsionGroup
      (AddCommGroup.torsion (TauCeti.WorkedExamples.curve11a3.baseChange ℚ).toAffine.Point) :=
  Or.inl ⟨5, by decide, ⟨TauCeti.WorkedExamples.curve11a3TorsionAddEquiv⟩⟩

/-- The congruent-number elliptic curve $Y^2 = X^3 - X$ over `ℚ`. -/
def congruentNumberCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

/-- Unfolded formula for `congruentNumberCurve`. -/
theorem congruentNumberCurve_def :
    congruentNumberCurve = ⟨0, 0, 0, -1, 0⟩ := by
  rw [congruentNumberCurve]

/-- The congruent-number curve $Y^2 = X^3 - X$ is elliptic over `ℚ` (with discriminant `64`). -/
instance instIsEllipticCongruentNumberCurve : congruentNumberCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [congruentNumberCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def congruentNumberCurveZ : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -1, 0⟩

private instance : congruentNumberCurveZ.IsCharNeTwoNF :=
  ⟨rfl, rfl⟩

private lemma congruentNumberCurveZ_Δ : congruentNumberCurveZ.Δ = 64 := by
  norm_num [congruentNumberCurveZ, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma congruentNumberCurveZ_baseChange :
    congruentNumberCurveZ.baseChange ℚ = congruentNumberCurve := by
  simp [congruentNumberCurveZ, congruentNumberCurve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

private lemma equation_congruentNumberCurve_iff (x y : ℚ) :
    congruentNumberCurve.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [congruentNumberCurve]
  constructor <;> intro h <;> linear_combination h

private lemma nonsingular_congruentNumberCurve {x y : ℚ} (h : y ^ 2 = x ^ 3 - x) :
    congruentNumberCurve.toAffine.Nonsingular x y :=
  WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    ((equation_congruentNumberCurve_iff x y).mpr h)

private lemma int_coords_congruentNumberCurve {x₀ y₀ : ℤ}
    (heq : y₀ ^ 2 = x₀ ^ 3 - x₀) (hd : y₀ = 0 ∨ y₀ ^ 2 ∣ 64) :
    y₀ = 0 ∧ (x₀ = 0 ∨ x₀ = 1 ∨ x₀ = -1) := by
  have hy0 : y₀ = 0 := by
    rcases hd with rfl | hd
    · rfl
    · have hle : y₀ ^ 2 ≤ 64 := Int.le_of_dvd (by norm_num) hd
      have hxmin : -1 ≤ x₀ := by
        by_contra hlt
        push Not at hlt
        have hx2 : 4 ≤ x₀ ^ 2 := by nlinarith
        have hneg : x₀ ^ 3 - x₀ ≤ -6 := by nlinarith
        nlinarith [sq_nonneg y₀]
      have hxmax : x₀ ≤ 4 := by
        by_contra hgt
        push Not at hgt
        have hx2 : 25 ≤ x₀ ^ 2 := by nlinarith
        have hbig : 120 ≤ x₀ ^ 3 - x₀ := by nlinarith
        omega
      have hymin : -8 ≤ y₀ := by nlinarith
      have hymax : y₀ ≤ 8 := by nlinarith
      interval_cases x₀
      · nlinarith
      · nlinarith
      · nlinarith
      · interval_cases y₀ <;> omega
      · interval_cases y₀ <;> omega
      · interval_cases y₀ <;> omega
  refine ⟨hy0, ?_⟩
  subst hy0
  have hfac : x₀ * (x₀ - 1) * (x₀ + 1) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hfac with h01 | hm1
  · rcases mul_eq_zero.mp h01 with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

private lemma coords_torsion_congruentNumberCurve {x y : ℚ}
    (hns : congruentNumberCurve.toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns)) :
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  have hns' : (congruentNumberCurveZ.baseChange ℚ).toAffine.Nonsingular x y := by
    rwa [congruentNumberCurveZ_baseChange]
  have htor' : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hns') := by
    cases congruentNumberCurveZ_baseChange
    exact htor
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns' htor'
  have hd := WeierstrassCurve.y_eq_zero_or_sq_dvd_Δ_of_torsion hns' htor' hx₀ hy₀
  rw [congruentNumberCurveZ_Δ] at hd
  have heqQ : y ^ 2 = x ^ 3 - x := (equation_congruentNumberCurve_iff x y).mp hns.1
  simp only [algebraMap_int_eq, eq_intCast] at hx₀ hy₀
  subst hx₀ hy₀
  have heqZ : y₀ ^ 2 = x₀ ^ 3 - x₀ := by exact_mod_cast heqQ
  obtain ⟨rfl, hx⟩ := int_coords_congruentNumberCurve heqZ hd
  refine ⟨by norm_num, ?_⟩
  rcases hx with rfl | rfl | rfl <;> simp

private def cncP0 : congruentNumberCurve.toAffine.Point :=
  .some 0 0 (nonsingular_congruentNumberCurve (by norm_num))

private def cncP1 : congruentNumberCurve.toAffine.Point :=
  .some 1 0 (nonsingular_congruentNumberCurve (by norm_num))

private def cncPm1 : congruentNumberCurve.toAffine.Point :=
  .some (-1) 0 (nonsingular_congruentNumberCurve (by norm_num))

private lemma cncP0_add_self : cncP0 + cncP0 = 0 := by
  rw [cncP0, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
  simp [congruentNumberCurve, WeierstrassCurve.Affine.negY]

private lemma cncP1_add_self : cncP1 + cncP1 = 0 := by
  rw [cncP1, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl]
  simp [congruentNumberCurve, WeierstrassCurve.Affine.negY]

private lemma cncP0_add_cncP1 : cncP0 + cncP1 = cncPm1 := by
  rw [cncP0, cncP1, cncPm1,
    WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num : (0 : ℚ) ≠ 1),
    WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [congruentNumberCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]

private lemma cncP0_mem_torsion :
    cncP0 ∈ AddCommGroup.torsion congruentNumberCurve.toAffine.Point :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, by rw [two_nsmul, cncP0_add_self]⟩

private lemma cncP1_mem_torsion :
    cncP1 ∈ AddCommGroup.torsion congruentNumberCurve.toAffine.Point :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, by rw [two_nsmul, cncP1_add_self]⟩

private def zmodTwoHom {G : Type*} [AddCommGroup G] (g : G) (hg : g + g = 0) :
    ZMod 2 →+ G where
  toFun a := if a = 0 then 0 else g
  map_zero' := by simp
  map_add' a b := by
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · simp
    · simp
    · simp
    · simp [h11, hg]

private def congruentNumberCurveTorsionHom :
    ZMod 2 × ZMod 2 →+ AddCommGroup.torsion congruentNumberCurve.toAffine.Point :=
  (zmodTwoHom ⟨cncP0, cncP0_mem_torsion⟩ (Subtype.ext cncP0_add_self)).coprod
    (zmodTwoHom ⟨cncP1, cncP1_mem_torsion⟩ (Subtype.ext cncP1_add_self))

private lemma congruentNumberCurveTorsionHom_zero_zero :
    (congruentNumberCurveTorsionHom (0, 0)).1 = 0 := by
  simp [congruentNumberCurveTorsionHom]

private lemma congruentNumberCurveTorsionHom_one_zero :
    (congruentNumberCurveTorsionHom (1, 0)).1 = cncP0 := by
  simp [congruentNumberCurveTorsionHom, zmodTwoHom]

private lemma congruentNumberCurveTorsionHom_zero_one :
    (congruentNumberCurveTorsionHom (0, 1)).1 = cncP1 := by
  simp [congruentNumberCurveTorsionHom, zmodTwoHom]

private lemma congruentNumberCurveTorsionHom_one_one :
    (congruentNumberCurveTorsionHom (1, 1)).1 = cncPm1 := by
  simp [congruentNumberCurveTorsionHom, zmodTwoHom, cncP0_add_cncP1]

private lemma congruentNumberCurveTorsionHom_bijective :
    Function.Bijective congruentNumberCurveTorsionHom := by
  refine ⟨(injective_iff_map_eq_zero congruentNumberCurveTorsionHom).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    have hval : (congruentNumberCurveTorsionHom (a, b)).1 = 0 := congrArg Subtype.val h
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · rfl
    · rw [congruentNumberCurveTorsionHom_zero_one] at hval
      exact absurd hval (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · rw [congruentNumberCurveTorsionHom_one_zero] at hval
      exact absurd hval (WeierstrassCurve.Affine.Point.some_ne_zero _)
    · rw [congruentNumberCurveTorsionHom_one_one] at hval
      exact absurd hval (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · rintro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x, y, hns⟩
    · exact ⟨(0, 0), Subtype.ext congruentNumberCurveTorsionHom_zero_zero⟩
    · obtain ⟨rfl, hx⟩ := coords_torsion_congruentNumberCurve hns hQ
      rcases hx with rfl | rfl | rfl
      · exact ⟨(1, 0), Subtype.ext congruentNumberCurveTorsionHom_one_zero⟩
      · exact ⟨(0, 1), Subtype.ext congruentNumberCurveTorsionHom_zero_one⟩
      · exact ⟨(1, 1), Subtype.ext congruentNumberCurveTorsionHom_one_one⟩

/-- Explicit additive equivalence (under standard Lean axioms) identifying the rational torsion
subgroup of the congruent-number curve `Y^2 = X^3 - X` over `ℚ` with `ZMod 2 × ZMod 2`, whose
inverse sends `(1, 0)`, `(0, 1)`, and `(1, 1)` to `(0, 0)`, `(1, 0)`, and `(-1, 0)`
respectively. -/
noncomputable def congruentNumberCurveTorsionAddEquiv :
    AddCommGroup.torsion congruentNumberCurve.toAffine.Point ≃+ ZMod 2 × ZMod 2 :=
  (AddEquiv.ofBijective congruentNumberCurveTorsionHom
    congruentNumberCurveTorsionHom_bijective).symm

@[simp]
theorem congruentNumberCurveTorsionAddEquiv_symm_apply_one_zero :
    (congruentNumberCurveTorsionAddEquiv.symm (1, 0)).1 =
      .some 0 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
        rw [congruentNumberCurve_def, WeierstrassCurve.Affine.equation_iff]; norm_num)) :=
  congruentNumberCurveTorsionHom_one_zero

@[simp]
theorem congruentNumberCurveTorsionAddEquiv_symm_apply_zero_one :
    (congruentNumberCurveTorsionAddEquiv.symm (0, 1)).1 =
      .some 1 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
        rw [congruentNumberCurve_def, WeierstrassCurve.Affine.equation_iff]; norm_num)) :=
  congruentNumberCurveTorsionHom_zero_one

@[simp]
theorem congruentNumberCurveTorsionAddEquiv_symm_apply_one_one :
    (congruentNumberCurveTorsionAddEquiv.symm (1, 1)).1 =
      .some (-1) 0 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
        rw [congruentNumberCurve_def, WeierstrassCurve.Affine.equation_iff]; norm_num)) :=
  congruentNumberCurveTorsionHom_one_one

/-- Base case (`ℤ/2ℤ × ℤ/2ℤ`, under standard Lean axioms): the rational torsion subgroup of the
congruent-number curve `Y^2 = X^3 - X` over `ℚ` is isomorphic to `ZMod 2 × ZMod 2`, hence
satisfies `IsMazurTorsionGroup` with a non-cyclic bicyclic type. -/
theorem isMazurTorsionGroup_congruentNumberCurve :
    IsMazurTorsionGroup (AddCommGroup.torsion congruentNumberCurve.toAffine.Point) :=
  Or.inr ⟨1, by decide, ⟨congruentNumberCurveTorsionAddEquiv⟩⟩

end BaseCases

/-! ### Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- `11` is prime, supplying the `Field (ZMod 11)` instance for finite-field counterexamples. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

/-- The elliptic curve `Y^2 = X^3 + X + 5` over `ZMod 11`, which has `11` rational points. -/
def f11Order11Curve : WeierstrassCurve (ZMod 11) :=
  ⟨0, 0, 0, 1, 5⟩

/-- Unfolded formula for `f11Order11Curve`. -/
theorem f11Order11Curve_def :
    f11Order11Curve = ⟨0, 0, 0, 1, 5⟩ := by
  rw [f11Order11Curve]

/-- The curve `Y^2 = X^3 + X + 5` over `ZMod 11` is elliptic (discriminant `4 ≠ 0` in
`ZMod 11`). -/
instance instIsEllipticF11Order11Curve : f11Order11Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

/-- The torsion subgroup of `Y^2 = X^3 + X + 5` over `ZMod 11` has cardinality `11`. -/
theorem natCard_torsion_f11Order11Curve :
    Nat.card (AddCommGroup.torsion f11Order11Curve.toAffine.Point) = 11 := by
  have hcard : Nat.card f11Order11Curve.toAffine.Point = 11 := by
    rw [← f11Order11Curve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun xy : ZMod 11 × ZMod 11 ↦ xy.2 ^ 2 = xy.1 ^ 3 + xy.1 + 5)
        fun xy ↦ by
          rw [WeierstrassCurve.Affine.equation_iff]
          simp [f11Order11Curve]),
      Nat.card_eq_fintype_card]
    decide
  have hfin : Finite f11Order11Curve.toAffine.Point :=
    Nat.finite_of_card_ne_zero (by omega)
  have htop : AddCommGroup.torsion f11Order11Curve.toAffine.Point = ⊤ := by
    refine eq_top_iff.mpr fun P _ ↦ ?_
    exact isOfFinAddOrder_of_finite P
  rw [htop]
  simpa only [Nat.card_congr (AddSubgroup.topEquiv.toEquiv)] using hcard

/-- **Finite-field sharpness counterexample (under standard Lean axioms):** over `ZMod 11`, the
elliptic curve `Y^2 = X^3 + X + 5` has torsion group of cardinality `11 ∉ mazurAllowedCards`, so
Mazur's classification fails when `ℚ` is replaced by a finite field. -/
theorem not_isMazurTorsionGroup_f11Order11Curve :
    ¬ IsMazurTorsionGroup (AddCommGroup.torsion f11Order11Curve.toAffine.Point) := by
  apply not_isMazurTorsionGroup_of_natCard_not_mem
  rw [natCard_torsion_f11Order11Curve]
  decide

/-- **Infinite torsion over `AlgebraicClosure ℚ` (under standard Lean axioms):** for every
elliptic curve `W` over `ℚ`, the torsion subgroup of `W` over `AlgebraicClosure ℚ` is infinite,
since for every `N ≥ 1` its `N`-torsion contains a copy of `ZMod N × ZMod N` of cardinality
`N ^ 2`. -/
theorem infinite_torsion_algebraicClosure [DecidableEq (AlgebraicClosure ℚ)]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Infinite (AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point) := by
  have hd : ‹DecidableEq (AlgebraicClosure ℚ)› = Classical.decEq (AlgebraicClosure ℚ) :=
    Subsingleton.elim _ _
  cases hd
  classical
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  set N : ℕ :=
    Nat.card (AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hN : (N : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  obtain ⟨e⟩ := (W.baseChange (AlgebraicClosure ℚ)).torsion_addEquiv_prod N hN
  let f : ZMod N × ZMod N →
      AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point :=
    fun p ↦ ⟨(e.symm p).1,
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hNpos, by
        simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val (AddSubgroup.torsionBy.nsmul (e.symm p))⟩⟩
  have hf : Function.Injective f := fun p q hpq ↦ by
    have hval : (e.symm p).1 = (e.symm q).1 :=
      congrArg (fun x : AddCommGroup.torsion _ ↦ x.1) hpq
    exact e.symm.injective (Subtype.ext hval)
  have hle : Nat.card (ZMod N × ZMod N) ≤
      Nat.card (AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :=
    Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_zmod, ← sq] at hle
  have hsq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  omega

/-- **Algebraic-closure sharpness counterexample (under standard Lean axioms):** over
`AlgebraicClosure ℚ`, the torsion subgroup of any elliptic curve `W` over `ℚ` is infinite (by
`infinite_torsion_algebraicClosure`), so Mazur's classification fails when `ℚ` is replaced by its
algebraic closure. -/
theorem not_isMazurTorsionGroup_algebraicClosure [DecidableEq (AlgebraicClosure ℚ)]
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ¬ IsMazurTorsionGroup
      (AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point) := by
  have : Infinite (AddCommGroup.torsion (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point) :=
    infinite_torsion_algebraicClosure W
  exact not_isMazurTorsionGroup_of_infinite

/-- **Dimension-`2` sharpness counterexample (under standard Lean axioms):** there exists a
`2`-dimensional abelian variety `A` over `ℚ` (namely the square of `11a3`) whose rational torsion
subgroup is isomorphic to `ZMod 5 × ZMod 5` (cardinality `25 > 16`), so Mazur's classification
fails in dimension `> 1`. -/
theorem exists_dim_two_rat_abelianVariety_not_isMazurTorsionGroup :
    ∃ A : AbelianVariety ℚ,
      A.dim = 2 ∧
        Nat.card (AddCommGroup.torsion (PointGroup A (𝟙_ (Over (Spec (.of ℚ)))))) = 25 ∧
          ¬ IsMazurTorsionGroup
            (AddCommGroup.torsion (PointGroup A (𝟙_ (Over (Spec (.of ℚ)))))) := by
  let W : WeierstrassCurve ℚ := TauCeti.WorkedExamples.curve11a3.baseChange ℚ
  let E : AbelianVariety ℚ := W.toAbelianVariety
  let ePt : PointGroup E (𝟙_ (Over (Spec (.of ℚ)))) ≃+ W.toAffine.Point :=
    toAbelianVarietyPointGroupAddEquiv W
  let eTorE : AddCommGroup.torsion (PointGroup E (𝟙_ (Over (Spec (.of ℚ))))) ≃+ ZMod 5 :=
    (addEquivTorsionCongr ePt).trans TauCeti.WorkedExamples.curve11a3TorsionAddEquiv
  let eTorProd :
      AddCommGroup.torsion (PointGroup (E.prod E) (𝟙_ (Over (Spec (.of ℚ))))) ≃+
        ZMod 5 × ZMod 5 :=
    (addEquivTorsionCongr (pointGroupProdAddEquiv E E (𝟙_ (Over (Spec (.of ℚ)))))).trans
      ((torsionProdAddEquiv _ _).trans (eTorE.prodCongr eTorE))
  have hcard :
      Nat.card (AddCommGroup.torsion (PointGroup (E.prod E) (𝟙_ (Over (Spec (.of ℚ)))))) = 25 := by
    rw [Nat.card_congr eTorProd.toEquiv, Nat.card_prod, Nat.card_zmod]
  refine ⟨E.prod E, W.dim_prod_toAbelianVariety W, hcard, ?_⟩
  apply not_isMazurTorsionGroup_of_natCard_not_mem
  rw [hcard]
  decide

end SharpnessCounterexamples

end PaperLib.AlgebraicGeometry.AbelianVariety
