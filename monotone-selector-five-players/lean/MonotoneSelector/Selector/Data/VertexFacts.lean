import MonotoneSelector.Selector.Check
import MonotoneSelector.Selector.Vertices

/-! Kernel checks of the vertex data: 1,291 entries, each a balanced weight vector
(masks `1..30`, positive weights, column sums `1`). Fully proved by `decide +kernel`. -/

namespace Selector.Data

theorem vertexData_length : Selector.vertexData.length = 1291 := by decide +kernel

theorem vertexData_ok : Selector.vertexData.all Selector.vertexOK = true := by decide +kernel

end Selector.Data
