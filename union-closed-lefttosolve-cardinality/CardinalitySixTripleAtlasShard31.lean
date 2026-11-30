import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard124Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.forceUnion 2 24
  (.badScore 1)))))))))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 4 18 (.badScore 2)))))) (.forceUnion 2 12 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion
  4 18 (.badScore 0)))) (.forceUnion 4 17 (.forbidScore 0 13 (.badScore 2)))))))))) (.forceUnion 3 10 (.forceUnion 4
  10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22
  (.forbidUnion 2 20 (.badScore 1)))))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 13
  (.forbidScore 0 21 (.forceScore 0 24 (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.forceUnion 2 24 (.badScore 1))))))
  (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 2))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 4 18 (.forbidScore 0 20 (.badScore 1))))))))
  (.forceUnion 2 17 (.forceUnion 4 17 (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0 13
  (.forbidScore 0 20 (.badScore 1))) (.forceUnion 4 18 (.badScore 2))))))))))))

theorem sixTripleShard124 : UpperAtlasSound sixTripleRawAtlas 3900735581 66338 :=
  upperAtlas_from_check _ _ _ sixTripleShard124Trace (by decide +kernel)

def sixTripleShard125Trace : SixTripleTrace :=
  .forceUnion 2 9 (.forceUnion 3 4 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forbidUnion 2 20 (.badScore 1)))))) (.forceUnion 3 18
  (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 21 (.forceScore 0 24 (.forceUnion 2 24 (.badScore 2))))))))
  (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14 (.forbidScore 0 22
  (.forbidUnion 2 20 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 4 18 (.badScore 2))))))) (.forceUnion 2 12
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0)))))))))) (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 21
  (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 22 (.badScore
  1)) (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 2)))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25
  (.badScore 1))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 1)))))))))))

theorem sixTripleShard125 : UpperAtlasSound sixTripleRawAtlas 3900736093 65826 :=
  upperAtlas_from_check _ _ _ sixTripleShard125Trace (by decide +kernel)

def sixTripleShard126Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0 13 (.forbidScore 0 14 (.forbidScore 0 20
  (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))))) (.forceUnion 4 18 (.forbidScore 0 13
  (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 25 (.forceScore 0 26
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))))) (.forceUnion 2 12 (.forceUnion 5 12 (.badScore 0))))
  (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 4 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.badScore 1)))))))))) (.forceUnion 2
  17 (.forceUnion 4 17 (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0 13 (.forbidScore 0 20
  (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 4 18 (.badScore 2)))))))) (.forceUnion 5 12
  (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0
  14 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 20
  (.forbidScore 0 21 (.forceScore 0 24 (.badScore 1)))))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 0 26 (.split 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore
  1))))) (.forceUnion 4 18 (.badScore 2)))))))) (.forceUnion 2 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4
  17 (.badScore 0)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0
  26 (.forceScore 1 18 (.forceUnion 4 18 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 0 26 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 4 18 (.forbidScore 0
  20 (.forceScore 0 24 (.badScore 1)))))))))) (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18
  (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18
  (.badScore 0))))))))))))))

theorem sixTripleShard126 : UpperAtlasSound sixTripleRawAtlas 3900735549 65794 :=
  upperAtlas_from_check _ _ _ sixTripleShard126Trace (by decide +kernel)

def sixTripleShard127Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 16 (.forceUnion 4 16 (.forceUnion 2 20 (.split 3 (.split 5 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 4 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 2 9 (.forceUnion 4 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forbidScore 0 14 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10
  16 (.forceScore 1 7 (.forceScore 0 17 (.forceUnion 2 17 (.badScore 2))))))))))) (.forceUnion 2 5 (.forceUnion 5 16
  (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 2)))))))) (.forceUnion 3 4
  (.forceUnion 3 16 (.split 5 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12
  (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 3 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 2))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forceScore
  2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 0)))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 1)))))))))) (.forceUnion 5 16 (.split 9 (.forceScore 0 11 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 2)))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16 (.forceScore 0 26
  (.forceScore 2 10 (.forceUnion 4 10 (.forbidScore 0 12 (.badScore 2)))))))))))))))))

theorem sixTripleShard127 : UpperAtlasSound sixTripleRawAtlas 3900801045 258 :=
  upperAtlas_from_check _ _ _ sixTripleShard127Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
