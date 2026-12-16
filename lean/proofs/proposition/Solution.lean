import Target
import KaupBoussinesq

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro c hm hd _
  exact ⟨KaupBoussinesq.critical_points c hm hd,KaupBoussinesq.critical_values c hm hd⟩
