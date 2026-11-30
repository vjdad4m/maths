import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard164Trace : SixTripleTrace :=
  .forceUnion 1 10 (.forceUnion 1 12 (.forceUnion 2 12 (.split 17 (.forceScore 1 7 (.forceScore 1 18 (.forceUnion 1
  18 (.forceUnion 10 18 (.badScore 1))))) (.forceUnion 2 17 (.split 18 (.forceScore 1 7 (.forceScore 1 20
  (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0))))) (.forceUnion 10 18 (.forceScore 1 7 (.forceScore 1 20
  (.forceUnion 1 20 (.badScore 2))))))))))

theorem sixTripleShard164 : UpperAtlasSound sixTripleRawAtlas 3900740623 66416 :=
  upperAtlas_from_check _ _ _ sixTripleShard164Trace (by decide +kernel)

def sixTripleShard165Trace : SixTripleTrace :=
  .forceUnion 2 9 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))) (.split 13 (.split 14 (.split 19 (.forceScore 1 21
  (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))) (.split 21 (.forceScore 1 22 (.forbidScore 1 25 (.forbidScore
  1 26 (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28
  (.covered))))))) (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))))))
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))))))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.split 24 (.split 7 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 1 24
  (.badScore 2)))))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 7 (.split 13 (.forceScore 2 14 (.forceScore 1
  21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))) (.split 13 (.split 14 (.forbidScore 2 21
  (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 1 28 (.covered)))))) (.split 21
  (.forceScore 1 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22
  (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))))) (.split 14 (.split 21 (.forceScore 1 22
  (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22 (.forbidScore 1 25
  (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))))) (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25
  (.badScore 1))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.forceUnion 2 20
  (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 9 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1
  13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1
  21 (.badScore 2))))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))) (.forceScore 2 7
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))))

theorem sixTripleShard165 : UpperAtlasSound sixTripleRawAtlas 3900736015 71024 :=
  upperAtlas_from_check _ _ _ sixTripleShard165Trace (by decide +kernel)

def sixTripleShard166Trace : SixTripleTrace :=
  .forceUnion 1 12 (.forceUnion 2 9 (.forceUnion 2 12 (.split 17 (.forceScore 1 7 (.forceScore 1 18 (.forceUnion 1
  18 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0))))))) (.forceUnion 2 17 (.forceUnion 9 17
  (.forceScore 1 7 (.forceScore 1 18 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2))))))))))

theorem sixTripleShard166 : UpperAtlasSound sixTripleRawAtlas 3900740111 66928 :=
  upperAtlas_from_check _ _ _ sixTripleShard166Trace (by decide +kernel)

def sixTripleShard167Trace : SixTripleTrace :=
  .forceUnion 1 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1
  14 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 1 24 (.forbidScore 1 25 (.forbidScore 1 26
  (.forbidScore 0 28 (.covered))))))))))) (.forceUnion 1 20 (.forceUnion 2 20 (.split 24 (.split 7 (.forbidScore 1
  13 (.forbidScore 1 14 (.badScore 2))) (.split 13 (.split 14 (.forbidScore 2 19 (.forceScore 0 25 (.badScore 1)))
  (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forceScore 0 25
  (.badScore 1)))))) (.forceUnion 1 24 (.badScore 1)))))) (.forceUnion 1 18 (.forceUnion 10 18 (.split 20
  (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 1 20
  (.forceUnion 2 20 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 9 17 (.split 18 (.split 20 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 1 20 (.forceUnion 2 20
  (.badScore 2)))) (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))))))
  (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 9 17
  (.badScore 1))))))))

theorem sixTripleShard167 : UpperAtlasSound sixTripleRawAtlas 3900737039 65904 :=
  upperAtlas_from_check _ _ _ sixTripleShard167Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
