import Target
import PolygonCount.CountCheck

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hpos
  exact (not_lt_of_ge (hpos 13 (by decide) (PolygonCount.ehrhart 13)
    (PolygonCount.ehrhart_eval 13) 1)) (PolygonCount.negative_coeff PolygonCount.samples_verified)
