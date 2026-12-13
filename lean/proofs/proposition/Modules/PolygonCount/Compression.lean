import Mathlib

namespace PolygonCount

variable {ι : Type*} [Fintype ι]

abbrev Labelings (r : ι → ι → Prop) (m : ℕ) :=
  {f : ι → Fin m // ∀ i j, r i j → f i ≤ f j}

abbrev SurjectiveLabelings (r : ι → ι → Prop) (m : ℕ) :=
  {f : ι → Fin m // (∀ i j, r i j → f i ≤ f j) ∧ Function.Surjective f}

private def used {m : ℕ} (f : ι → Fin m) : Finset (Fin m) :=
  Finset.univ.image f

private theorem mem_used {m : ℕ} (f : ι → Fin m) (i : ι) :
    f i ∈ used f :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private noncomputable def uses {m : ℕ} (r : ι → ι → Prop) (f : Labelings r m) :
    Fin (Fintype.card ι + 1) :=
  ⟨(used f.val).card, Nat.lt_succ_of_le
    (Finset.card_image_le.trans_eq Finset.card_univ)⟩

private noncomputable def fiberEquiv {m k : ℕ} (r : ι → ι → Prop)
    (s : Finset (Fin m)) (hs : s.card = k) :
    {f : Labelings r m // used f.val = s} ≃ SurjectiveLabelings r k := by
  let e := s.orderIsoOfFin hs
  refine {
    toFun := fun f => ⟨fun i => e.symm ⟨f.val.val i, Eq.mp (congrArg (fun S => f.val.val i ∈ S) f.property)
        (mem_used f.val.val i)⟩,
      fun i j hij => e.symm.monotone (f.val.property i j hij), ?_⟩
    invFun := fun f => ⟨⟨fun i => (e (f.val i)).val,
      fun i j hij => e.monotone (f.property.1 i j hij)⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rename_i f
    intro y
    have hm : (e y).val ∈ used f.val.val := by
      rw [f.property]
      exact (e y).property
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    exact ⟨i, e.symm_apply_eq.mpr (Subtype.ext he)⟩
  · rename_i f
    ext y
    constructor
    · intro hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (e (f.val i)).property
    · intro hy
      obtain ⟨i, hi⟩ := f.property.2 (e.symm ⟨y, hy⟩)
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      change (e (f.val i)).val = y
      rw [hi, e.apply_symm_apply]
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro f
    apply Subtype.ext
    funext i
    exact e.symm_apply_apply _

private noncomputable def usedSet {m : ℕ} (r : ι → ι → Prop)
    (k : Fin (Fintype.card ι + 1)) (f : {f : Labelings r m // uses r f = k}) :
    {s : Finset (Fin m) // s.card = k.val} :=
  ⟨used f.val.val, congrArg Fin.val f.property⟩

private noncomputable def groupedEquiv {m : ℕ} (r : ι → ι → Prop)
    (k : Fin (Fintype.card ι + 1)) :
    {f : Labelings r m // uses r f = k} ≃
      {s : Finset (Fin m) // s.card = k.val} × SurjectiveLabelings r k.val :=
  (Equiv.sigmaFiberEquiv (usedSet r k)).symm.trans <|
    (Equiv.sigmaCongrRight fun s =>
      (show {f : {f : Labelings r m // uses r f = k} // usedSet r k f = s} ≃
          {f : Labelings r m // used f.val = s.val} from
        { toFun := fun f => ⟨f.val.val, congrArg Subtype.val f.property⟩
          invFun := fun f => ⟨⟨f.val, Fin.ext (by
            change (used f.val.val).card = k.val
            rw [f.property, s.property])⟩,
            Subtype.ext f.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans (fiberEquiv r s.val s.property)).trans
      (Equiv.sigmaEquivProd _ _)

theorem card_labelings (r : ι → ι → Prop) (m : ℕ) :
    Nat.card (Labelings r m) =
      ∑ k : Fin (Fintype.card ι + 1), m.choose k.val * Nat.card (SurjectiveLabelings r k.val) := by
  classical
  let e := (Equiv.sigmaFiberEquiv (uses (m := m) r)).symm.trans
    (Equiv.sigmaCongrRight (groupedEquiv (m := m) r))
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_prod]
  congr 1
  let e' : {s : Finset (Fin m) // s.card = k.val} ≃
      (Finset.univ.powersetCard k.val : Finset (Finset (Fin m))) :=
    Equiv.subtypeEquivRight fun s => by simp
  rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  simp

noncomputable def countPolynomial (r : ι → ι → Prop) : Polynomial ℚ :=
  ∑ k : Fin (Fintype.card ι + 1),
    (Nat.card (SurjectiveLabelings r k.val) : ℚ) •
      (Polynomial.preHilbertPoly ℚ k.val k.val).comp (Polynomial.X + 1)

theorem countPolynomial_eval (r : ι → ι → Prop) (t : ℕ) :
    (countPolynomial r).eval (t : ℚ) = Nat.card (Labelings r (t + 1)) := by
  rw [card_labelings, Nat.cast_sum, countPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_smul, Polynomial.eval_comp]
  have h : (Polynomial.X + 1 : Polynomial ℚ).eval (t : ℚ) = ((t + 1 : ℕ) : ℚ) := by
    simp
  rw [h, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ k.val (by omega),
    show t + 1 + k.val - k.val = t + 1 by omega, Nat.cast_mul]
  exact mul_comm _ _


theorem countPolynomial_degree (r : ι → ι → Prop) :
    (countPolynomial r).natDegree ≤ Fintype.card ι := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  refine (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  rw [Polynomial.natDegree_preHilbertPoly, ← Polynomial.C_1, Polynomial.natDegree_add_C, Polynomial.natDegree_X, mul_one]
  exact Nat.le_of_lt_succ k.isLt

end PolygonCount
