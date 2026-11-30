import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard152Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.split 12 (.split 17 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))) (.forceUnion 4 17 (.badScore 2)))
  (.forceUnion 1 12 (.badScore 0))))))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))
  (.forceUnion 4 17 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 1 12 (.badScore 0))))))))) (.forceUnion 4 9
  (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 12 (.split 17
  (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 4 17 (.forbidScore 0 14
  (.badScore 2)))) (.forceUnion 6 12 (.badScore 0))))))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 12 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))))))))))

theorem sixTripleShard152 : UpperAtlasSound sixTripleRawAtlas 3900735603 65804 :=
  upperAtlas_from_check _ _ _ sixTripleShard152Trace (by decide +kernel)

def sixTripleShard153Trace : SixTripleTrace :=
  .forceUnion 1 4 (.clash 5)

theorem sixTripleShard153 : UpperAtlasSound sixTripleRawAtlas 3900735515 65828 :=
  upperAtlas_from_check _ _ _ sixTripleShard153Trace (by decide +kernel)

def sixTripleShard154Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1)))))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 4 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion
  4 18 (.badScore 0)))) (.forceUnion 4 17 (.forbidScore 0 14 (.badScore 2)))))))))) (.forceUnion 1 10 (.forceUnion 4
  10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20
  (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 13
  (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.split 18 (.forbidScore 0 13 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24 (.badScore 2)))))
  (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 1 12 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore
  0)))))))))))))

theorem sixTripleShard154 : UpperAtlasSound sixTripleRawAtlas 3900735547 66372 :=
  upperAtlas_from_check _ _ _ sixTripleShard154Trace (by decide +kernel)

def sixTripleShard155Trace : SixTripleTrace :=
  .forceUnion 3 4 (.forceUnion 3 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 1 18
  (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1))))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14
  (.forbidScore 0 22 (.forceScore 0 24 (.badScore 2)))) (.forceUnion 4 18 (.badScore 2))))))) (.split 17
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 4 18
  (.forbidScore 0 20 (.badScore 1)))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26
  (.split 18 (.forbidScore 0 14 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 4 18 (.badScore 2)))))))))
  (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))
  (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 3 17
  (.forceUnion 4 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 22 (.badScore 1)) (.forceUnion 4 18 (.forceUnion 10
  18 (.badScore 2)))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1))) (.forceUnion 3 17
  (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 1)))))))))))

theorem sixTripleShard155 : UpperAtlasSound sixTripleRawAtlas 3900736059 65860 :=
  upperAtlas_from_check _ _ _ sixTripleShard155Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
