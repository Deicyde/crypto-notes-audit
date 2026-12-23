import Bisection.Run.Numbers

namespace Bisection.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

-- Test equalities, strengthening the directions required by the paper.
theorem redVertexFloor : (lastBound true redLast fun a _ => a) = 5000008 := by decide +kernel
theorem blueVertexFloor : (lastBound false blueLast fun a _ => a) = 4999977 := by decide +kernel
theorem redEdgeFloor : lastBound true redLast and = 4599419 := by decide +kernel
theorem blueEdgeFloor : lastBound false blueLast and = 4599387 := by decide +kernel

#print axioms redVertexFloor
#print axioms blueVertexFloor
#print axioms redEdgeFloor
#print axioms blueEdgeFloor
end Bisection.Certificate
