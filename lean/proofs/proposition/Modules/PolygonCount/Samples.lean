import PolygonCount.Scan

namespace PolygonCount

def finiteSum (f : Fin m → ℕ) : ℕ := (List.ofFn f).sum

theorem finiteSum_eq (f : Fin m → ℕ) : finiteSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finiteSum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [finiteSum, List.ofFn_succ, List.sum_cons]
    exact congrArg (fun x => f 0 + x) (ih (f ∘ Fin.succ))


private def column {m : ℕ} (b : Fin m) : ℕ → Vector ℕ m
  | 0 => Vector.ofFn fun a => if a = b then 1 else 0
  | k + 1 => scanColumn (column b k)

private theorem get_column {m : ℕ} (b : Fin m) (k : ℕ) (a : Fin m) :
    (column b k).get a = walkCount k a b := by
  induction k generalizing a with
  | zero => simp [column, walkCount]
  | succ k ih => simp [column, scanColumn_get, walkCount, ih]

def diagonalEntry {m : ℕ} (a : Fin m) : ℕ := (column a 13).get a

def traceComputed (m : ℕ) : ℕ := finiteSum fun a : Fin m => diagonalEntry a

theorem traceComputed_eq (m : ℕ) : traceComputed m = cycleSum 13 m := by
  rw [cycleSum_eq (k := 12)]
  simp [traceComputed, diagonalEntry, finiteSum_eq, get_column]

end PolygonCount
