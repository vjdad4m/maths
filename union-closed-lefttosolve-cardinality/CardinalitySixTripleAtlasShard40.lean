import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard160Trace : SixTripleTrace :=
  .split 18 (.split 20 (.split 24 (.split 7 (.split 11 (.split 13 (.forceScore 2 14 (.forbidScore 2 19 (.forbidScore
  0 21 (.badScore 1)))) (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.badScore 1))) (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1))))) (.split 13 (.split 14 (.forbidScore 2 19 (.forceScore 1 21 (.badScore 2)))
  (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))) (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21
  (.badScore 2)))))) (.split 11 (.split 13 (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.forbidScore 0 22
  (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1)))))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))))) (.split 13 (.split 14 (.split 19 (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 2 21 (.forbidScore 2 22 (.forbidScore 1
  25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))))) (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21
  (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))
  (.split 14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore
  1))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.forceScore 1 7 (.forbidScore 1 11 (.badScore 2)))))) (.forceUnion 1
  20 (.forceUnion 2 20 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 1 18
  (.split 20 (.split 24 (.split 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore
  2))))) (.split 11 (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1)))))) (.split 13 (.forceScore 2 14 (.forbidScore 2 21 (.forbidScore 2 22 (.forbidScore 1 25
  (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))))) (.split 14 (.forbidScore 2 21 (.forbidScore 2 22
  (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))))) (.split 21 (.forceScore 1 22 (.forceScore
  0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))))))) (.forceUnion 1 24 (.badScore 2)))
  (.forceUnion 1 20 (.badScore 2))))

theorem sixTripleShard160 : UpperAtlasSound sixTripleRawAtlas 3900735503 202608 :=
  upperAtlas_from_check _ _ _ sixTripleShard160Trace (by decide +kernel)

def sixTripleShard161Trace : SixTripleTrace :=
  .forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 1 21 (.badScore 2))))) (.split 11 (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))))) (.split 13 (.forceScore 2 14 (.forbidScore 2 21
  (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))))) (.split 14
  (.forbidScore 2 21 (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))))
  (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20 (.badScore 2))) (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 20 (.forbidScore 2 21 (.forbidScore 2 22 (.forbidScore 1 24
  (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28 (.covered)))))))))))))

theorem sixTripleShard161 : UpperAtlasSound sixTripleRawAtlas 3900866575 71536 :=
  upperAtlas_from_check _ _ _ sixTripleShard161Trace (by decide +kernel)

def sixTripleShard162Trace : SixTripleTrace :=
  .forceUnion 1 12 (.forceUnion 2 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore
  1))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 11
  (.forbidScore 0 21 (.badScore 1))) (.forceScore 0 11 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 1 24
  (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))))) (.forceUnion 2 17 (.split 18 (.split 20
  (.split 24 (.split 7 (.forbidScore 1 11 (.forbidScore 0 21 (.badScore 1))) (.forceScore 0 11 (.forbidScore 0 21
  (.badScore 1)))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.split 20
  (.split 24 (.split 7 (.forceScore 2 11 (.forceScore 1 21 (.badScore 2))) (.split 11 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20
  (.badScore 2)))))))

theorem sixTripleShard162 : UpperAtlasSound sixTripleRawAtlas 3900739599 67440 :=
  upperAtlas_from_check _ _ _ sixTripleShard162Trace (by decide +kernel)

def sixTripleShard163Trace : SixTripleTrace :=
  .forceUnion 1 10 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))) (.split 13 (.split 14 (.split 19 (.forceScore 1 21
  (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))) (.split 21 (.forceScore 1 22 (.forbidScore 1 25 (.forbidScore
  1 26 (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28
  (.covered))))))) (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))))))
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))))))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.split 24 (.split 7 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 1 24
  (.badScore 2)))))) (.forceUnion 1 18 (.forceUnion 10 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13
  (.badScore 2)) (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21
  (.badScore 2))))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2)))))) (.forceUnion 2 17 (.split
  18 (.split 20 (.split 24 (.split 7 (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1
  14 (.forceScore 1 21 (.badScore 2)))) (.split 13 (.split 14 (.forbidScore 2 21 (.forbidScore 2 22 (.forbidScore 1
  25 (.forbidScore 1 26 (.forbidScore 1 28 (.covered)))))) (.split 21 (.forceScore 1 22 (.forbidScore 1 25
  (.forbidScore 1 26 (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26
  (.forbidScore 0 28 (.covered))))))) (.split 14 (.split 21 (.forceScore 1 22 (.forbidScore 1 25 (.forbidScore 1 26
  (.forbidScore 0 28 (.covered))))) (.forbidScore 2 22 (.forbidScore 1 25 (.forbidScore 1 26 (.forbidScore 0 28
  (.covered)))))) (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))))))) (.forceUnion 1 24
  (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 2)))) (.forceUnion 10 18
  (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))))

theorem sixTripleShard163 : UpperAtlasSound sixTripleRawAtlas 3900736527 70512 :=
  upperAtlas_from_check _ _ _ sixTripleShard163Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
