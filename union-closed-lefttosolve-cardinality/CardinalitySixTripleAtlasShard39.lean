import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard156Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.split 18 (.forbidScore 0 13 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))))) (.forceUnion 4 18 (.forbidScore 0 13 (.badScore 2))))))))
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))))))))) (.forceUnion 1 12 (.forceUnion 6 12 (.badScore 0)))) (.forceUnion 1 10
  (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 4 18 (.forbidScore 0 13
  (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.badScore 1)))))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 22
  (.forceScore 0 24 (.badScore 1))))) (.forceUnion 4 18 (.badScore 2)))))))) (.forceUnion 1 12 (.forceScore 0 17
  (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 3 9 (.forceUnion 4 9 (.split 10 (.split 12
  (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 18 (.forbidScore 0 14 (.forbidScore 0 20
  (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21
  (.forceScore 0 24 (.badScore 1)))))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26
  (.split 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1)))))
  (.forceUnion 4 18 (.badScore 2)))))))) (.forceUnion 6 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.badScore 0)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forceScore 1 18 (.forceUnion 4 18 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 0 26 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 4 18 (.forbidScore 0
  20 (.forceScore 0 24 (.badScore 1)))))))))) (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 4 18
  (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18
  (.badScore 0)))))))))))))

theorem sixTripleShard156 : UpperAtlasSound sixTripleRawAtlas 3900735611 65796 :=
  upperAtlas_from_check _ _ _ sixTripleShard156Trace (by decide +kernel)

def sixTripleShard157Trace : SixTripleTrace :=
  .forceUnion 1 4 (.forceUnion 1 16 (.forceUnion 4 16 (.forceUnion 1 20 (.split 3 (.split 6 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 1 10 (.forceUnion 4 10
  (.forceUnion 10 16 (.forceScore 2 7 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 1 10 (.forceUnion 4
  10 (.forceUnion 10 16 (.forceScore 1 7 (.forceScore 0 18 (.forceUnion 1 18 (.badScore 2))))))))))) (.forceUnion 1
  6 (.forceUnion 6 16 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 2))))))))
  (.forceUnion 3 4 (.forceUnion 3 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  1 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore
  2 12 (.forceUnion 12 16 (.badScore 1)))))))))) (.forceUnion 6 16 (.split 9 (.forceScore 0 11 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 2)))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.forceScore 0 26
  (.forceScore 2 10 (.forceUnion 4 10 (.forbidScore 0 12 (.badScore 2)))))))))))))))))

theorem sixTripleShard157 : UpperAtlasSound sixTripleRawAtlas 3900801043 260 :=
  upperAtlas_from_check _ _ _ sixTripleShard157Trace (by decide +kernel)

def sixTripleShard158Trace : SixTripleTrace :=
  .forceUnion 1 4 (.forceUnion 1 8 (.forceUnion 4 8 (.forceUnion 1 12 (.split 16 (.split 3 (.split 6 (.split 10
  (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18
  (.forbidScore 0 7 (.badScore 1)))))) (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 7 (.badScore
  1)) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18 (.badScore 2)))))))) (.forceUnion 1 10 (.forceUnion 4 10
  (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 4 17 (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 1 6
  (.forceUnion 6 8 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))))
  (.forceUnion 3 4 (.forceUnion 3 8 (.split 6 (.split 10 (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 14
  (.forbidScore 0 21 (.badScore 1))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18
  (.forbidScore 0 14 (.forbidScore 0 22 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 14
  (.badScore 2))))))))) (.forceUnion 4 10 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 17
  (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 8 18 (.badScore 1)))))))))) (.forceUnion 6 8 (.split 10
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0)))))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore
  1)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 4 18
  (.forbidScore 0 20 (.badScore 1))))))))))))))) (.forceUnion 1 16 (.forceUnion 4 16 (.forceUnion 1 20 (.forceUnion
  8 16 (.forceUnion 1 24 (.forceUnion 4 24 (.split 3 (.split 6 (.forceScore 1 7 (.forceScore 0 10 (.forceUnion 1 10
  (.badScore 1)))) (.forceUnion 1 6 (.forceUnion 6 8 (.badScore 0)))) (.forceUnion 3 4 (.forceUnion 3 8 (.forceUnion
  3 16 (.split 6 (.forbidScore 1 14 (.badScore 2)) (.forceUnion 6 8 (.forceUnion 6 16 (.badScore 0))))))))))))))))))

theorem sixTripleShard158 : UpperAtlasSound sixTripleRawAtlas 3900735763 4 :=
  upperAtlas_from_check _ _ _ sixTripleShard158Trace (by decide +kernel)

def sixTripleShard159Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard159 : UpperAtlasSound sixTripleRawAtlas 3900735495 65816 :=
  upperAtlas_from_check _ _ _ sixTripleShard159Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
