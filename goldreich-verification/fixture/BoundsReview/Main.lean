import BoundsReview.Statements
import BoundsReview.Bounds

namespace BoundsReview

theorem exact_endpoints : ExactEndpoints := BoundCheck.endpoints
theorem linear_bound : LinearBound := BoundCheck.linear
theorem paper_bound : PaperBound := BoundCheck.paperPower
theorem general_bound : GeneralBound := BoundCheck.formalPower

end BoundsReview
