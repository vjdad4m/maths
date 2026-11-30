import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard96Trace : SixTripleTrace :=
  .forceUnion 4 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 1)))))))) (.forceUnion 4 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 1))))) (.forceUnion 4 10
  (.forceUnion 9 10 (.badScore 1))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 19
  (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))))))
  (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))) (.forceUnion 4
  10 (.forceUnion 9 10 (.forceUnion 10 16 (.badScore 1)))))))))) (.forceUnion 5 16 (.split 6 (.split 9 (.split 10
  (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 0 11
  (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forceScore 0 11 (.forceScore
  0 19 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 9 10 (.forceUnion 10 16 (.badScore 1)))))))) (.forceUnion 5 6
  (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 4 9 (.badScore 0))))))))

theorem sixTripleShard96 : UpperAtlasSound sixTripleRawAtlas 3900801041 270 :=
  upperAtlas_from_check _ _ _ sixTripleShard96Trace (by decide +kernel)

def sixTripleShard97Trace : SixTripleTrace :=
  .forceUnion 3 4 (.forceUnion 3 16 (.forceUnion 4 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2)))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10 16 (.badScore
  1)))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 25 (.badScore 2))) (.forceUnion
  3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 3 9 (.forceUnion 4 9
  (.forceUnion 9 16 (.split 10 (.forceScore 0 26 (.badScore 2)) (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 1
  12 (.badScore 2))))))))))) (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 25
  (.badScore 2))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 0 25 (.badScore 2))))))
  (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forceScore 0 26 (.badScore 2)) (.forceUnion 4 10
  (.forceUnion 10 16 (.forbidScore 1 12 (.badScore 2))))))))) (.forceUnion 6 16 (.split 9 (.forceScore 0 10
  (.forceUnion 3 10 (.forceUnion 4 10 (.badScore 0)))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16
  (.forceScore 0 10 (.forceUnion 4 10 (.badScore 0)))))))))))))

theorem sixTripleShard97 : UpperAtlasSound sixTripleRawAtlas 3900801049 262 :=
  upperAtlas_from_check _ _ _ sixTripleShard97Trace (by decide +kernel)

def sixTripleShard98Trace : SixTripleTrace :=
  .forceUnion 4 8 (.split 5 (.split 6 (.split 9 (.split 10 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1))
  (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 7 (.badScore 1))))) (.forceUnion 4 17 (.forceUnion 8 17
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 4 10 (.forceScore 1 7
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 8 17
  (.badScore 1)))))))))) (.forceUnion 4 9 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.forceScore 0 10 (.forceUnion 4 10 (.badScore 0))))))))) (.forceUnion 6 8 (.split 9 (.split 10 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.split 17 (.forceScore 0 11 (.forceScore
  0 19 (.forceScore 0 25 (.badScore 1)))) (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 26 (.badScore 1)))))))) (.forceUnion 4 9 (.forceScore 1 7 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1))))))))) (.forceUnion 5 8 (.split 6 (.split 9 (.split 10 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.forceUnion 4 10 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))))) (.split 10 (.split 17 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1)))) (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 26 (.badScore 1))))))) (.forceUnion 4 10 (.forceUnion 9 10 (.badScore 1))))) (.forceUnion 5 6
  (.forceUnion 6 8 (.forceScore 0 9 (.forceScore 0 10 (.forceUnion 9 10 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0)))))))))))

theorem sixTripleShard98 : UpperAtlasSound sixTripleRawAtlas 3900735761 65550 :=
  upperAtlas_from_check _ _ _ sixTripleShard98Trace (by decide +kernel)

def sixTripleShard99Trace : SixTripleTrace :=
  .forceUnion 3 4 (.forceUnion 3 8 (.forceUnion 4 8 (.split 5 (.split 6 (.split 9 (.split 10 (.split 17 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 3 18
  (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceUnion 8 17 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 4 10 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 8 17 (.badScore 2)))))))))
  (.forceUnion 4 9 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 10 (.forbidScore 0 14 (.forceScore
  0 17 (.forceUnion 8 17 (.badScore 2)))) (.forceUnion 4 10 (.badScore 1)))))))) (.forceUnion 6 8 (.split 9 (.split
  10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 4 17
  (.badScore 2))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion
  3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 26 (.forbidScore 1 13 (.forceScore 1 18 (.badScore
  2))))))))) (.forceUnion 4 9 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 25 (.forceScore 0 26 (.badScore
  1))))))))) (.forceUnion 5 8 (.split 6 (.split 9 (.split 10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 4 17 (.badScore 2))))))) (.forceUnion 4 10 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))) (.split 10 (.split 17 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 1)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 26
  (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))))) (.forceUnion 4 10 (.forceScore 1 17 (.forceUnion 3 17
  (.forceUnion 4 17 (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 6 8 (.split 9 (.forceScore 0 10 (.forceScore
  0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))) (.split 10 (.forceScore 0 17 (.forceUnion 3 17
  (.forceUnion 4 17 (.badScore 0)))) (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore
  0)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore
  0)))))))))))))))

theorem sixTripleShard99 : UpperAtlasSound sixTripleRawAtlas 3900735769 65542 :=
  upperAtlas_from_check _ _ _ sixTripleShard99Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
