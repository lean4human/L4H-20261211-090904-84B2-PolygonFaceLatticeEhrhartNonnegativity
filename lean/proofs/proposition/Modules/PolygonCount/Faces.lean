import Target
import PolygonCount.Compression

namespace PolygonCount

abbrev Face (n : ℕ) := Fin 2 ⊕ (Fin n ⊕ Fin n)

private def emptyFace {n : ℕ} : Face n := .inl 0
private def wholeFace {n : ℕ} : Face n := .inl 1
private def vertex {n : ℕ} (i : Fin n) : Face n := .inr (.inl i)
private def edge {n : ℕ} (i : Fin n) : Face n := .inr (.inr i)

inductive Incidence (n : ℕ) : Face n → Face n → Prop where
  | extremes : Incidence n emptyFace wholeFace
  | emptyVertex (i : Fin n) : Incidence n emptyFace (vertex i)
  | vertexEdge (i : Fin n) : Incidence n (vertex i) (edge i)
  | nextEdge (i : Fin n) : Incidence n (vertex (PolygonFaceEhrhart.nextIndex i)) (edge i)
  | edgeWhole (i : Fin n) : Incidence n (edge i) wholeFace

private def assign {n t : ℕ} (l : PolygonFaceEhrhart.Labeling n t) : Face n → Fin (t + 1)
  | .inl i => if i = 0 then l.1 else l.2.1
  | .inr (.inl i) => l.2.2.1 i
  | .inr (.inr i) => l.2.2.2 i

private def read {n t : ℕ} (f : Face n → Fin (t + 1)) : PolygonFaceEhrhart.Labeling n t :=
  (f emptyFace, f wholeFace, f ∘ vertex, f ∘ edge)

private theorem valid_assign {n t : ℕ} (l : PolygonFaceEhrhart.Labeling n t)
    (h : PolygonFaceEhrhart.IsWeakLabeling l) :
    ∀ i j, Incidence n i j → assign l i ≤ assign l j := by
  intro i j hij
  rcases h with ⟨h, ho⟩
  cases hij with
  | extremes => simpa [assign, emptyFace, wholeFace] using h
  | emptyVertex i => simpa [assign, emptyFace, vertex] using (ho i).1
  | vertexEdge i => exact (ho i).2.1
  | nextEdge i => exact (ho i).2.2.1
  | edgeWhole i => simpa [assign, edge, wholeFace] using (ho i).2.2.2

private def faceLabelingEquiv (n t : ℕ) :
    {l : PolygonFaceEhrhart.Labeling n t // PolygonFaceEhrhart.IsWeakLabeling l} ≃
      Labelings (Incidence n) (t + 1) where
  toFun l := ⟨assign l.val, valid_assign l.val l.property⟩
  invFun f := ⟨read f.val, f.property _ _ Incidence.extremes,
    fun i => ⟨f.property _ _ (.emptyVertex i), f.property _ _ (.vertexEdge i),
      f.property _ _ (.nextEdge i), f.property _ _ (.edgeWhole i)⟩⟩
  left_inv l := by
    apply Subtype.ext
    rcases l with ⟨⟨a, b, v, e⟩, h⟩
    simp [read, assign, emptyFace, wholeFace]
    exact ⟨rfl, rfl⟩
  right_inv f := by
    apply Subtype.ext
    funext i
    rcases i with i | (i | i)
    · fin_cases i <;> simp [read, assign, emptyFace, wholeFace]
    · rfl
    · rfl

noncomputable def ehrhart (n : ℕ) : Polynomial ℚ := countPolynomial (Incidence n)

theorem ehrhart_eval (n t : ℕ) :
    (ehrhart n).eval (t : ℚ) = PolygonFaceEhrhart.latticePointCount n t := by
  unfold ehrhart PolygonFaceEhrhart.latticePointCount
  rw [countPolynomial_eval, Nat.card_congr (faceLabelingEquiv n t)]

theorem ehrhart_degree (n : ℕ) : (ehrhart n).natDegree ≤ 2 * n + 2 := by
  apply (countPolynomial_degree (Incidence n)).trans
  simp [two_mul, add_comm]

end PolygonCount
