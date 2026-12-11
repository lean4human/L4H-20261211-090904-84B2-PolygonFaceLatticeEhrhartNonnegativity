import Mathlib

def PolygonFaceEhrhart.nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

abbrev PolygonFaceEhrhart.Labeling (n t : ℕ) :=
  Fin (t + 1) × Fin (t + 1) × (Fin n → Fin (t + 1)) × (Fin n → Fin (t + 1))

/-- The four entries label the empty face, whole polygon, vertices, and edges. -/
def PolygonFaceEhrhart.IsWeakLabeling {n t : ℕ}
    (labels : PolygonFaceEhrhart.Labeling n t) : Prop :=
  let emptyFace := labels.1
  let wholeFace := labels.2.1
  let vertex := labels.2.2.1
  let edge := labels.2.2.2
  emptyFace ≤ wholeFace ∧
    ∀ i : Fin n,
      emptyFace ≤ vertex i ∧ vertex i ≤ edge i ∧
        vertex (PolygonFaceEhrhart.nextIndex i) ≤ edge i ∧ edge i ≤ wholeFace

/-- Integer points in the dilated order polytope are weak face labelings. -/
noncomputable def PolygonFaceEhrhart.latticePointCount (n t : ℕ) : ℕ :=
  Nat.card {labels : PolygonFaceEhrhart.Labeling n t //
    PolygonFaceEhrhart.IsWeakLabeling (n := n) (t := t) labels}

def PolygonFaceEhrhart.IsEhrhartPolynomial (n : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ t : ℕ, p.eval (t : ℚ) = (PolygonFaceEhrhart.latticePointCount n t : ℚ)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : Polynomial ℚ, PolygonFaceEhrhart.IsEhrhartPolynomial n p →
    ∀ j : ℕ, 0 ≤ p.coeff j
