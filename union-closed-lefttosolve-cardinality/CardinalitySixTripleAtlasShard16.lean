import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard64Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 2 8 (.forceUnion 1 10 (.split 6 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20
  (.badScore 2)))))))) (.forceUnion 1 18 (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.forceScore 1 20 (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 8 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 20 (.badScore 2))))) (.forceUnion 8 18 (.forceScore 1 7
  (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 1 12 (.forceUnion 2 12 (.badScore 1)))) (.forceUnion 1 6
  (.forceUnion 6 8 (.split 12 (.split 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20
  (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 0))))))) (.forceUnion 1 18 (.forceUnion 6 18
  (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2)))))))) (.forceUnion 2 17
  (.forceUnion 8 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20 (.badScore
  2))))) (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 1 12 (.forceScore
  1 17 (.forceUnion 2 17 (.forceUnion 8 17 (.badScore 1)))))))))))

theorem sixTripleShard64 : UpperAtlasSound sixTripleRawAtlas 3900735758 65585 :=
  upperAtlas_from_check _ _ _ sixTripleShard64Trace (by decide +kernel)

def sixTripleShard65Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 2 5 (.forceUnion 2 8 (.forceUnion 1 10 (.forceUnion 5 8 (.split 6 (.split 12 (.split
  17 (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20
  (.forceUnion 8 20 (.badScore 0))))))) (.forceUnion 1 18 (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20
  (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17
  (.split 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 2 20 (.badScore 2)))) (.forceUnion 8 18 (.forbidScore
  1 14 (.badScore 2)))))))) (.forceUnion 2 12 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8
  17 (.badScore 1))))))) (.forceUnion 6 8 (.split 12 (.split 17 (.split 18 (.forceScore 1 19 (.forceScore 1 20
  (.forceUnion 1 20 (.badScore 0)))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forceScore 1 20
  (.forceUnion 1 20 (.badScore 0))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.split 18
  (.forceScore 1 20 (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18 (.forceUnion 8 18 (.forceScore 1 20
  (.badScore 2))))))))) (.split 17 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18
  (.badScore 1))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 6 18
  (.forceUnion 8 18 (.badScore 1)))))))))))))))

theorem sixTripleShard65 : UpperAtlasSound sixTripleRawAtlas 3900735790 65553 :=
  upperAtlas_from_check _ _ _ sixTripleShard65Trace (by decide +kernel)

def sixTripleShard66Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 8 (.forceUnion 1 16 (.forceUnion 2 8 (.forceUnion 1 10 (.forceUnion 2 16
  (.forceUnion 1 18 (.forceUnion 8 16 (.forceUnion 1 24 (.forceUnion 2 24 (.split 5 (.split 6 (.forceScore 1 7
  (.forbidScore 1 12 (.badScore 2))) (.forceUnion 1 6 (.forceUnion 6 8 (.forceUnion 6 16 (.forbidScore 1 12
  (.badScore 2)))))) (.forceUnion 2 5 (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.forbidScore 1 12 (.badScore 2))
  (.forceUnion 6 8 (.forceUnion 6 16 (.forbidScore 1 12 (.badScore 2))))))))))))))))))

theorem sixTripleShard66 : UpperAtlasSound sixTripleRawAtlas 3900801286 17 :=
  upperAtlas_from_check _ _ _ sixTripleShard66Trace (by decide +kernel)

def sixTripleShard67Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard67 : UpperAtlasSound sixTripleRawAtlas 3900735510 65801 :=
  upperAtlas_from_check _ _ _ sixTripleShard67Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
