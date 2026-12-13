import Target

namespace PolygonCount

private def intervalEquiv {m : ℕ} (a b : Fin m) :
    Set.Icc a b ≃ Fin (b.val + 1 - a.val) where
  toFun x := ⟨x.val.val - a.val, by
    have ha := x.property.1
    have hb := x.property.2
    change a.val ≤ x.val.val at ha
    change x.val.val ≤ b.val at hb
    omega⟩
  invFun i := ⟨⟨a.val + i.val, by have := i.isLt; have := b.isLt; omega⟩,
    by have := i.isLt; constructor <;> simp only [Fin.le_def] <;> omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have ha := x.property.1
    change a.val ≤ x.val.val at ha
    change a.val + (x.val.val - a.val) = x.val.val
    omega
  right_inv i := by
    apply Fin.ext
    change a.val + i.val - a.val = i.val
    omega

private abbrev LabelFiber {n t : ℕ} (a b : Fin (t + 1)) :=
  { l : { l : PolygonFaceEhrhart.Labeling n t // PolygonFaceEhrhart.IsWeakLabeling l }
      // (l.val.1, l.val.2.1) = (a, b) }

private abbrev Choices {n m : ℕ} (v : Fin n → Fin m) :=
  (i : Fin n) → {e : Fin m // max (v i) (v (PolygonFaceEhrhart.nextIndex i)) ≤ e}

private theorem choices_heq {n m : ℕ} {v w : Fin n → Fin m} (h : v = w)
    (l : Choices v) (l' : Choices w) (hl : ∀ i, (l i).val = (l' i).val) : l ≍ l' := by
  subst w
  exact heq_of_eq (funext fun i => Subtype.ext (hl i))

private def relativeEquiv {n t : ℕ} {a b : Fin (t + 1)} (hab : a ≤ b) :
    LabelFiber (n := n) a b ≃
      (Σ v : Fin n → Fin (b.val + 1 - a.val), Choices v) := by
  let e := intervalEquiv a b
  have monotone (x y : Set.Icc a b) : e x ≤ e y ↔ x.val ≤ y.val := by
    have hx := x.property.1
    have hy := y.property.1
    change a.val ≤ x.val.val at hx
    change a.val ≤ y.val.val at hy
    change x.val.val - a.val ≤ y.val.val - a.val ↔ x.val.val ≤ y.val.val
    omega
  let toRel (v : Fin n → Fin (t+1)) (l : Fin n → Fin (t+1))
      (h : ∀ i, a ≤ v i ∧ v i ≤ l i ∧
        v (PolygonFaceEhrhart.nextIndex i) ≤ l i ∧ l i ≤ b) :
      (Σ f : Fin n → Fin (b.val + 1-a.val), Choices f) :=
    ⟨fun i => e ⟨v i, (h i).1, (h i).2.1.trans (h i).2.2.2⟩,
      fun i => ⟨e ⟨l i, (h i).1.trans (h i).2.1, (h i).2.2.2⟩,
        max_le ((monotone _ _).mpr (h i).2.1) ((monotone _ _).mpr (h i).2.2.1)⟩⟩
  refine {
    toFun := ?_
    invFun := ?_
    left_inv := ?_
    right_inv := ?_
  }
  · rintro ⟨⟨⟨a', b', v, l⟩, h⟩, hpair⟩
    change (a',b') = (a,b) at hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact toRel v l h.2
  · rintro ⟨v, l⟩
    refine ⟨⟨(a, b, fun i => (e.symm (v i)).val, fun i => (e.symm (l i).val).val),
      hab, fun i => ⟨(e.symm (v i)).property.1, ?_, ?_,
        (e.symm (l i).val).property.2⟩⟩, rfl⟩
    · apply (monotone _ _).mp
      simpa only [Equiv.apply_symm_apply] using (le_max_left _ _).trans (l i).property
    · apply (monotone _ _).mp
      simpa only [Equiv.apply_symm_apply] using (le_max_right _ _).trans (l i).property
  · rintro ⟨⟨⟨a', b', v, l⟩, h⟩, hpair⟩
    change (a',b') = (a,b) at hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    apply Subtype.ext
    apply Subtype.ext
    change (a', b', fun i => (e.symm (e ⟨v i, _⟩)).val,
      fun i => (e.symm (e ⟨l i, _⟩)).val) = (a', b', v, l)
    simp
  · rintro ⟨v, l⟩
    have hv : (fun i => e (e.symm (v i))) = v := by simp
    apply Sigma.ext hv
    apply choices_heq hv
    intro i
    change e (e.symm (l i).val) = (l i).val
    simp

def transition {m : ℕ} (u v : Fin m) : ℕ := m - max u.val v.val

def cycleSum (n m : ℕ) : ℕ :=
  ∑ v : Fin n → Fin m, ∏ i, transition (v i) (v (PolygonFaceEhrhart.nextIndex i))

private theorem card_choices {n m : ℕ} (v : Fin n → Fin m) :
    Nat.card (Choices v) = ∏ i, transition (v i) (v (PolygonFaceEhrhart.nextIndex i)) := by
  classical
  unfold Choices
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  let a := max (v i) (v (PolygonFaceEhrhart.nextIndex i))
  let b : Fin m := ⟨m - 1, by have := a.isLt; omega⟩
  have hb (x : Fin m) : x ≤ b := by change x.val ≤ m - 1; have := x.isLt; omega
  let e : {x : Fin m // a ≤ x} ≃ Set.Icc a b :=
    Equiv.subtypeEquivRight fun x => ⟨fun h => ⟨h, hb x⟩, And.left⟩
  change Nat.card {x : Fin m // a ≤ x} = m - max (v i).val (v (PolygonFaceEhrhart.nextIndex i)).val
  rw [Nat.card_congr (e.trans (intervalEquiv a b)), Nat.card_fin]
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  change m - 1 + 1 - a.val = _
  rw [Nat.sub_add_cancel hm]
  rfl

theorem latticePointCount_eq (n t : ℕ) :
    PolygonFaceEhrhart.latticePointCount n t =
      ∑ b : Fin (t + 1), ∑ a : Fin (t + 1),
        if a ≤ b then cycleSum n (b.val + 1 - a.val) else 0 := by
  classical
  let e := (Equiv.sigmaFiberEquiv
    (fun l : {l : PolygonFaceEhrhart.Labeling n t // PolygonFaceEhrhart.IsWeakLabeling l} =>
      (l.val.1, l.val.2.1))).symm
  unfold PolygonFaceEhrhart.latticePointCount
  rw [Nat.card_congr e, Nat.card_sigma, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ≤ b
  · simp only [ha, ite_true]
    change Nat.card (LabelFiber a b) = _
    rw [Nat.card_congr (relativeEquiv (n := n) ha), Nat.card_sigma]
    simp only [card_choices, cycleSum]
  · simp only [ha, ite_false]
    have hempty : IsEmpty (LabelFiber (n := n) a b) := ⟨by
      rintro ⟨⟨⟨a', b', v, l⟩, h⟩, hpair⟩
      change (a',b') = (a,b) at hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ha h.1⟩
    let _ := hempty
    change Nat.card (LabelFiber (n := n) a b) = 0
    simp

end PolygonCount
