import PolygonCount.Transfer

namespace PolygonCount

private def chainWeight {m : ℕ} : (k : ℕ) → (Fin (k + 1) → Fin m) → Fin m → ℕ
  | 0, v, b => transition (v 0) b
  | k + 1, v, b => transition (v 0) (v 1) * chainWeight k (v ∘ Fin.succ) b

private theorem chainWeight_prod {m : ℕ} : ∀ (k : ℕ) (v : Fin (k + 1) → Fin m) (b : Fin m),
    chainWeight k v b =
      (∏ i : Fin k, transition (v i.castSucc) (v i.succ)) * transition (v (Fin.last k)) b := by
  intro k
  induction k with
  | zero => intro v b; simp [chainWeight, show Fin.last 0 = 0 from rfl]
  | succ k ih =>
    intro v b
    rw [chainWeight, ih, Fin.prod_univ_succ]
    simp only [Function.comp_apply, Fin.succ_last, mul_assoc]
    rfl

private theorem cycleWeight_eq {m k : ℕ} (v : Fin (k + 1) → Fin m) :
    (∏ i, transition (v i) (v (PolygonFaceEhrhart.nextIndex i))) =
      chainWeight k v (v 0) := by
  rw [chainWeight_prod, Fin.prod_univ_castSucc]
  have h (i : Fin k) : PolygonFaceEhrhart.nextIndex i.castSucc = i.succ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  have h' : PolygonFaceEhrhart.nextIndex (Fin.last k) = 0 := by
    apply Fin.ext
    exact Nat.mod_self (k + 1)
  simp only [h, h']

def walkCount {m : ℕ} : ℕ → Fin m → Fin m → ℕ
  | 0, a, b => if a = b then 1 else 0
  | k + 1, a, b => ∑ u, transition a u * walkCount k u b

private theorem walkCount_succ {m : ℕ} : ∀ (k : ℕ) (a b : Fin m),
    (∑ v : Fin k → Fin m, chainWeight k (Fin.cons a v) b) = walkCount (k + 1) a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    rw [Fintype.sum_unique]
    simp [chainWeight, walkCount]
  | succ k ih =>
    intro a b
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp]
    rw [Fintype.sum_prod_type]
    change (∑ u : Fin m, ∑ v : Fin k → Fin m,
      chainWeight (k + 1) (Fin.cons a (Fin.cons u v)) b) =
      ∑ u, transition a u * walkCount (k + 1) u b
    apply Finset.sum_congr rfl
    intro u _
    rw [← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change chainWeight (k + 1) (Fin.cons a (Fin.cons u v)) b =
      transition a u * chainWeight k (Fin.cons u v) b
    simp [chainWeight, Function.comp_def]

theorem cycleSum_eq {m k : ℕ} :
    cycleSum (k + 1) m = ∑ a : Fin m, walkCount (k + 1) a a := by
  unfold cycleSum
  simp_rw [cycleWeight_eq]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact walkCount_succ k a a

end PolygonCount
