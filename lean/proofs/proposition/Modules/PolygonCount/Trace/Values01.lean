import PolygonCount.Samples

namespace PolygonCount

theorem trace01 : traceComputed 1 = 1 := by
  decide +kernel

theorem trace02 : traceComputed 2 = 271443 := by
  decide +kernel

theorem trace03 : traceComputed 3 = 1385407029 := by
  decide +kernel

end PolygonCount
