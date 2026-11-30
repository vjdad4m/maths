import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard0Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceScore 0 19 (.badScore
  2))))) (.split 12 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 1 19 (.badScore 2)))) (.forceUnion 10 12
  (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))))) (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 1 19 (.badScore 2)))) (.forceUnion 9 12 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))))
  (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))))))
  (.split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2)))) (.forceUnion
  6 12 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))))) (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0
  11 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))) (.forceScore 2 7 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 2)))))) (.split 17 (.forbidScore 0 7 (.badScore 1)) (.split 18 (.forbidScore 0 7
  (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))))) (.split 10 (.split 12 (.split 17 (.split
  18 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))) (.forceUnion 6 18 (.forceScore 0 11
  (.forceScore 0 19 (.badScore 2))))) (.forceUnion 9 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 1 19
  (.badScore 2)))))) (.forceUnion 6 12 (.forceUnion 9 12 (.forbidScore 0 7 (.badScore 1))))) (.forceUnion 6 10
  (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 9 17
  (.badScore 1))))))))))

theorem sixTripleShard0 : UpperAtlasSound sixTripleRawAtlas 3900735488 65855 :=
  upperAtlas_from_check _ _ _ sixTripleShard0Trace (by decide +kernel)

def sixTripleShard1Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))))
  (.forceUnion 5 12 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))))) (.split 12 (.split 17 (.split 18
  (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))) (.forceUnion 10 18 (.forceScore 1 7
  (.forceScore 0 11 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 5 17 (.forceScore 2 7 (.forceScore 0 11
  (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 5 12 (.forceUnion 10 12 (.forbidScore 0 7 (.badScore 1))))))
  (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore
  1)))) (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 2)))) (.split 17 (.forbidScore 0 7 (.badScore 1))
  (.forceUnion 5 17 (.forceUnion 9 17 (.forbidScore 0 7 (.badScore 1)))))) (.forceUnion 9 10 (.forceScore 1 7
  (.forbidScore 1 12 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 5 17 (.badScore 2)))))))))) (.forceUnion 5 6
  (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))))
  (.forceUnion 6 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 5 17
  (.badScore 0)))))))) (.forceUnion 5 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 14
  (.forceScore 0 17 (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 6 10 (.forceUnion 9 10 (.forbidScore 0 12
  (.forceScore 0 17 (.forceUnion 5 17 (.badScore 0))))))))))

theorem sixTripleShard1 : UpperAtlasSound sixTripleRawAtlas 3900735520 65823 :=
  upperAtlas_from_check _ _ _ sixTripleShard1Trace (by decide +kernel)

def sixTripleShard2Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore
  0 17 (.forceUnion 3 17 (.badScore 2))))))) (.split 17 (.split 18 (.forceScore 0 11 (.forceScore 0 19 (.forceScore
  0 25 (.badScore 1)))) (.forceUnion 3 18 (.forceScore 2 7 (.forceScore 0 11 (.forceScore 0 25 (.badScore 2))))))
  (.forceUnion 3 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 0 25 (.badScore 2))))))))
  (.forceUnion 3 10 (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))
  (.forceUnion 3 17 (.forceScore 2 7 (.forceScore 2 13 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 10 12
  (.forceScore 1 7 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 3 17 (.badScore 2))))))))) (.forceUnion 3 9
  (.split 10 (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.badScore 2)))) (.forceUnion 9 12 (.forceScore 1 7 (.forbidScore 1 14
  (.forceScore 1 17 (.forceUnion 3 17 (.badScore 2))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 1 7
  (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 9 12 (.badScore 1)))))

theorem sixTripleShard2 : UpperAtlasSound sixTripleRawAtlas 3900735496 65911 :=
  upperAtlas_from_check _ _ _ sixTripleShard2Trace (by decide +kernel)

def sixTripleShard3Trace : SixTripleTrace :=
  .forceUnion 3 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.badScore 2)))) (.forceUnion 3 17 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 0 25 (.badScore 2))))))
  (.forceUnion 6 12 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 3 17 (.badScore 2)))))))
  (.forceUnion 3 10 (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1)))) (.forceUnion 3 17 (.forceScore 2 13 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))
  (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0))))) (.forceUnion
  3 17 (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 2)))))))))) (.forceUnion 3 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forceScore
  0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceScore 0 25 (.badScore 2)))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 2 13 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 6 12
  (.forceUnion 9 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 9 17 (.badScore 1))))))) (.forceUnion 6 10
  (.split 12 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 2)))))
  (.forceUnion 3 17 (.forceUnion 9 17 (.forbidScore 1 13 (.badScore 2))))) (.forceUnion 9 12 (.badScore 1)))))))

theorem sixTripleShard3 : UpperAtlasSound sixTripleRawAtlas 3900735560 65847 :=
  upperAtlas_from_check _ _ _ sixTripleShard3Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
