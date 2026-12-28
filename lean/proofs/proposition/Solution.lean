import Target
import Arm1
import Arm7
import Arm14

theorem wishpool_solution : wishpool_target_prop :=
  Gordon.three.mpr ⟨Gordon.after1, Gordon.after7, Gordon.after14⟩
