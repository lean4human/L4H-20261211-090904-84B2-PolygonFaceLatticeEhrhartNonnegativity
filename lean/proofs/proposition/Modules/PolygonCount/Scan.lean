import PolygonCount.Walks

namespace PolygonCount

private def partialSums (l : List ℕ) := (l.scanl (· + ·) 0).drop 1

private theorem partialSums_ofFn {m : ℕ} (v : Fin m → ℕ) :
    partialSums (List.ofFn v) = List.ofFn (fun a => ∑ u with u ≤ a, v u) := by
  apply List.ext_getElem (by simp [partialSums])
  intro i hi h'i
  simp only [partialSums] at *
  rw [List.getElem_drop, List.getElem_scanl, ← List.sum_eq_foldl_nat,
    List.sum_take_ofFn, List.getElem_ofFn]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp [Fin.le_def]
  omega

private theorem sum_drop_ofFn {m : ℕ} (v : Fin m → ℕ) (i : ℕ) :
    ((List.ofFn v).drop i).sum = ∑ u with i ≤ u.val, v u := by
  have h := List.sum_take_add_sum_drop (List.ofFn v) i
  rw [List.sum_take_ofFn, List.sum_ofFn, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun u : Fin m => u.val < i) v] at h
  simpa only [add_right_inj, not_lt] using h

def scanColumn {m : ℕ} (previous : Vector ℕ m) : Vector ℕ m :=
  let atEdge := partialSums previous.toList
  let atVertex := atEdge.scanr (· + ·) 0
  ⟨(atVertex.take m).toArray, by
    simp [atVertex, atEdge, partialSums]⟩

private theorem transition_sum {m : ℕ} (a u : Fin m) :
    (∑ e : Fin m, if a ≤ e ∧ u ≤ e then 1 else 0) = transition a u := by
  simp_rw [← max_le_iff]
  rw [← Finset.card_filter]
  have h : (Finset.univ.filter fun e => max a u ≤ e) = Finset.Ici (max a u) := by
    ext e
    simp
  rw [h]
  rw [Fin.card_Ici]
  rfl

theorem scanColumn_get {m : ℕ} (previous : Vector ℕ m) (a : Fin m) :
    (scanColumn previous).get a = ∑ u, transition a u * previous.get u := by
  have hlist : previous.toList = List.ofFn previous.get := by
    rw [← Vector.toList_ofFn]
    exact congrArg Vector.toList (Vector.ofFn_getElem (xs := previous)).symm
  have ha : a.val < ((partialSums previous.toList).scanr (· + ·) 0 |>.take m).toArray.size := by
    simp [partialSums]
  change ((partialSums previous.toList).scanr (· + ·) 0 |>.take m).toArray[a.val]'ha = _
  rw [List.getElem_toArray, List.getElem_take, List.getElem_scanr, hlist,
    partialSums_ofFn, ← List.sum_eq_foldr, sum_drop_ofFn]
  simp only [← Fin.le_def, Finset.sum_filter]
  calc
    _ = ∑ e : Fin m, ∑ u : Fin m, (if a ≤ e ∧ u ≤ e then 1 else 0) * previous.get u := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : a ≤ e <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, transition_sum]

end PolygonCount
