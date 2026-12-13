import PolygonCount.Interpolation
import PolygonCount.Trace.Values28

namespace PolygonCount

private def evaluateTable (table : ℕ → ℕ) (t : ℕ) : ℕ :=
  finiteSum fun b : Fin (t + 1) => finiteSum fun a : Fin (t + 1) =>
    if a ≤ b then table (b.val + 1 - a.val) else 0

private theorem count_eq_table {table : ℕ → ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ 29 → traceComputed m = table m) (t : Fin 29) :
    PolygonFaceEhrhart.latticePointCount 13 t.val = evaluateTable table t.val := by
  rw [latticePointCount_eq, evaluateTable, finiteSum_eq]
  apply Finset.sum_congr rfl
  intro b _
  rw [finiteSum_eq]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : a ≤ b
  · have hab' : a.val ≤ b.val := hab
    simp only [hab, ite_true]
    rw [← traceComputed_eq]
    exact h _ (by omega) (by have := t.isLt; have := b.isLt; omega)
  · simp [hab]

private def traceTable (m : ℕ) : ℕ :=
  [0,
    1,
    271443,
    1385407029,
    874569107071,
    154424192534978,
    11590981980134136,
    471109005712845073,
    12073893516637797647,
    216054227528911051598,
    2899588931289770319928,
    30747252105854418602807,
    267900870986039891665533,
    1976658261038065237688965,
    12646583259151935165028659,
    71505544338055517905383002,
    362852466483982941465664294,
    1673644967862052696066138463,
    7091534775916075003484209649,
    27850704697432295249191815709,
    102151810477267331847970867095,
    352204279293140920190902505756,
    1147947037059968833062938517298,
    3554264799119307289506871036659,
    10498698066409011044245276217901,
    29697044023575712453995735900724,
    80710316446302004065351530568318,
    211382155607852560741336416052863,
    534907644994676627454203692327477,
    1310960487246736777485104974336647].getD m 0

private theorem traceTable_eq (m : ℕ) (hmin : 1 ≤ m) (hmax : m ≤ 29) :
    traceComputed m = traceTable m := by
  interval_cases m
  · exact trace01
  · exact trace02
  · exact trace03
  · exact trace04
  · exact trace05
  · exact trace06
  · exact trace07
  · exact trace08
  · exact trace09
  · exact trace10
  · exact trace11
  · exact trace12
  · exact trace13
  · exact trace14
  · exact trace15
  · exact trace16
  · exact trace17
  · exact trace18
  · exact trace19
  · exact trace20
  · exact trace21
  · exact trace22
  · exact trace23
  · exact trace24
  · exact trace25
  · exact trace26
  · exact trace27
  · exact trace28
  · exact trace29

private theorem checkCount (t : Fin 29) :
    evaluateTable traceTable t.val = sampledCounts.getD t.val 0 := by
  fin_cases t <;> decide +kernel

theorem samples_verified (t : Fin 29) :
    PolygonFaceEhrhart.latticePointCount 13 t.val = sampledCounts.getD t.val 0 :=
  (count_eq_table traceTable_eq t).trans (checkCount t)

end PolygonCount
