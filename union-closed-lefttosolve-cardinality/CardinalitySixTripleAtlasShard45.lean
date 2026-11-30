import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard180Trace : SixTripleTrace :=
  .forceUnion 1 10 (.forceUnion 2 5 (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.split 20 (.split 24 (.split 13
  (.split 14 (.forbidScore 2 22 (.forbidScore 2 25 (.forbidScore 2 26 (.forbidScore 0 28 (.covered))))) (.split 22
  (.split 25 (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))
  (.forceScore 0 25 (.badScore 2)))) (.split 14 (.split 22 (.split 25 (.forceScore 0 26 (.forbidScore 0 28
  (.covered))) (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))) (.forceScore 0 25 (.badScore 2))) (.forbidScore 0
  22 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 2)))) (.forceUnion 2 20
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 10 18 (.forceScore 2 13 (.forceScore 2 14
  (.forbidScore 2 20 (.forbidScore 2 22 (.forbidScore 1 24 (.forbidScore 1 25 (.forbidScore 0 28
  (.covered)))))))))))))

theorem sixTripleShard180 : UpperAtlasSound sixTripleRawAtlas 3900867631 70480 :=
  upperAtlas_from_check _ _ _ sixTripleShard180Trace (by decide +kernel)

def sixTripleShard181Trace : SixTripleTrace :=
  .forceUnion 1 10 (.forceUnion 1 12 (.forceUnion 2 5 (.forceUnion 2 12 (.split 17 (.split 18 (.forceScore 0 19
  (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 10 18 (.forceScore 1 20 (.forceUnion 1 20
  (.badScore 0)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.forbidScore 0 20 (.forbidScore 0 22 (.badScore
  1))) (.forceUnion 10 18 (.split 20 (.forceScore 1 22 (.forceScore 0 24 (.badScore 1))) (.forceUnion 2 20
  (.badScore 0)))))))))))

theorem sixTripleShard181 : UpperAtlasSound sixTripleRawAtlas 3900740655 66384 :=
  upperAtlas_from_check _ _ _ sixTripleShard181Trace (by decide +kernel)

def sixTripleShard182Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 9 (.forceUnion 5 9 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split
  14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 1 18 (.split
  20 (.split 24 (.split 14 (.split 21 (.split 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28
  (.covered)))) (.split 25 (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26 (.forbidScore 0 28
  (.covered))))) (.split 22 (.split 25 (.forceScore 0 26 (.forbidScore 0 28 (.covered))) (.forbidScore 1 26
  (.forbidScore 0 28 (.covered)))) (.forceScore 0 25 (.badScore 2)))) (.split 21 (.forceScore 1 22 (.forceScore 0 25
  (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 1 24 (.forceUnion 2 24
  (.badScore 1)))) (.forceUnion 1 20 (.forceUnion 2 20 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.split 20 (.split 24 (.split 14 (.forbidScore 2 22 (.forbidScore 1
  26 (.forbidScore 0 28 (.covered)))) (.forbidScore 0 22 (.badScore 1))) (.forceUnion 2 24 (.badScore 1)))
  (.forceUnion 2 20 (.badScore 2))) (.forceScore 2 14 (.forbidScore 2 20 (.forbidScore 2 22 (.forbidScore 1 24
  (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))))))))))) (.forceUnion 2 12 (.split 17 (.split 18 (.forceScore 0
  19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18 (.split 20 (.forceScore 1 21 (.forbidScore 0 22 (.badScore
  1))) (.forceUnion 1 20 (.badScore 0))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18
  (.forbidScore 0 20 (.badScore 1)) (.split 20 (.forceScore 1 22 (.forceScore 0 24 (.badScore 1))) (.forceUnion 2 20
  (.badScore 0))))))))))))

theorem sixTripleShard182 : UpperAtlasSound sixTripleRawAtlas 3900736047 66896 :=
  upperAtlas_from_check _ _ _ sixTripleShard182Trace (by decide +kernel)

def sixTripleShard183Trace : SixTripleTrace :=
  .forceUnion 1 10 (.forceUnion 2 5 (.forceUnion 5 9 (.split 12 (.split 17 (.split 18 (.split 20 (.forbidScore 1 14
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 1 24 (.forceScore 0 25 (.badScore 1)))))))
  (.forceUnion 1 20 (.forceUnion 2 20 (.forbidScore 0 14 (.forceScore 0 19 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1)))))))) (.forceUnion 1 18 (.forceUnion 10 18 (.split 20 (.forbidScore 1 14 (.forceScore 1 21
  (.forceScore 1 22 (.forbidScore 1 24 (.forbidScore 1 25 (.forbidScore 0 28 (.covered))))))) (.forceUnion 1 20
  (.forceUnion 2 20 (.forceScore 2 14 (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 9 17 (.split 18 (.split 20 (.forbidScore 1 14 (.forceScore 1 22 (.forbidScore 1 24 (.forbidScore 1 26
  (.forbidScore 0 28 (.covered)))))) (.forceUnion 2 20 (.forceScore 2 14 (.forceScore 0 24 (.badScore 1)))))
  (.forceUnion 10 18 (.forceScore 2 14 (.forceScore 1 20 (.badScore 2))))))))) (.forceUnion 2 12 (.split 17
  (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 10 18 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 10 18 (.badScore 1)))))))))))

theorem sixTripleShard183 : UpperAtlasSound sixTripleRawAtlas 3900737071 65872 :=
  upperAtlas_from_check _ _ _ sixTripleShard183Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
