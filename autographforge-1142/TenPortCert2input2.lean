import TenPortBoardInputs

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def input2 : Array (Origin) := #[
.sorted 3 4 6 4,
.upper 2 24704,
.sorted 6 7 3 2,
.lower 1 6017,
.tri 0 4 5,
.lower 5 4752400,
.upper 7 85987328,
.sorted 6 7 3 0,
.sorted 6 7 1 0,
.upper 3 3145988,
.upper 2 49280,
.upper 4 25182216,
.upper 1 2432,
.upper 1 6272,
.excluded 33163408,
.sorted 5 6 1 0,
.tri 1 2 7,
.upper 4 20987912,
.lower 4 29360648,
.lower 4 25444864,
.lower 4 25428488,
.tri 5 6 7,
.lower 5 34112528,
.sorted 4 5 5 4,
.upper 3 794628,
.upper 7 84017216
]

end CubicAttachment.TenTwoExit.Cert2
