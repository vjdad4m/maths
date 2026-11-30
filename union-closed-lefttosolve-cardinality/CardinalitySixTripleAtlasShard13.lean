import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard52Trace : SixTripleTrace :=
  .forceUnion 1 4 (.forceUnion 1 8 (.forceUnion 4 8 (.forceUnion 1 12 (.split 16 (.split 3 (.split 6 (.split 10
  (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18
  (.forbidScore 0 7 (.badScore 1)))))) (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 7 (.badScore
  1)) (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 2))))))) (.forceUnion 1 10 (.forceUnion 4 10 (.badScore 1))))
  (.forceUnion 1 6 (.forceUnion 6 8 (.forceScore 0 10 (.forceUnion 1 10 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0)))))))) (.forceUnion 3 4 (.forceUnion 3 8 (.split 6 (.split 10 (.split 17 (.split 18 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18
  (.forbidScore 0 14 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17
  (.split 18 (.forbidScore 0 14 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 8 18 (.badScore
  2)))))))) (.forceUnion 4 10 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.badScore
  1))))))) (.forceUnion 6 8 (.split 10 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))
  (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 4
  17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))))))))) (.forceUnion 1 16 (.forceUnion
  4 16 (.forceUnion 1 20 (.forceUnion 8 16 (.forceUnion 1 24 (.forceUnion 4 24 (.split 3 (.split 6 (.forceScore 1 7
  (.forceScore 0 10 (.badScore 1))) (.forceUnion 1 6 (.badScore 0))) (.forceUnion 3 4 (.forceUnion 3 8 (.forceUnion
  3 16 (.split 6 (.forbidScore 1 10 (.badScore 2)) (.forceUnion 6 8 (.badScore 0)))))))))))))))))

theorem sixTripleShard52 : UpperAtlasSound sixTripleRawAtlas 3900735762 5 :=
  upperAtlas_from_check _ _ _ sixTripleShard52Trace (by decide +kernel)

def sixTripleShard53Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard53 : UpperAtlasSound sixTripleRawAtlas 3900735494 65817 :=
  upperAtlas_from_check _ _ _ sixTripleShard53Trace (by decide +kernel)

def sixTripleShard54Trace : SixTripleTrace :=
  .split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.split 11 (.forceScore 2 13
  (.forbidScore 0 14 (.badScore 2))) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.split 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.badScore 2))) (.split 13 (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.badScore
  1))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21
  (.badScore 1))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.forceUnion 2 20
  (.badScore 2)))) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))))
  (.forceUnion 1 12 (.forceUnion 2 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1 18
  (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 1 20 (.badScore 0))))) (.forceUnion 2
  17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 1 20 (.badScore 0)))
  (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 2 21 (.forbidUnion 1 20 (.badScore 1))))))))))) (.forceUnion 1 10
  (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1
  19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 1 20 (.forceUnion 2 20 (.forceScore 2 7 (.forbidScore 0 13
  (.badScore 2)))))) (.forceUnion 1 18 (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14
  (.badScore 2))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2))
  (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore
  2))))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2)))))
  (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17 (.forceScore 1 18
  (.forceUnion 10 18 (.badScore 1))))))))))

theorem sixTripleShard54 : UpperAtlasSound sixTripleRawAtlas 3900735502 66417 :=
  upperAtlas_from_check _ _ _ sixTripleShard54Trace (by decide +kernel)

def sixTripleShard55Trace : SixTripleTrace :=
  .forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 1 20 (.forceUnion 2 20
  (.forceScore 2 7 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 7
  (.forbidScore 1 13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1
  14 (.forceScore 1 21 (.badScore 2))))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2)))))
  (.forceUnion 2 17 (.forceUnion 9 17 (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 18
  (.badScore 2)))))))) (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17
  (.forceUnion 9 17 (.badScore 1)))))))) (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2))))))) (.forceUnion 1 18
  (.forceUnion 10 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 2 17
  (.forceUnion 9 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forceUnion
  10 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17
  (.forceUnion 9 17 (.badScore 1)))))))))

theorem sixTripleShard55 : UpperAtlasSound sixTripleRawAtlas 3900736014 65905 :=
  upperAtlas_from_check _ _ _ sixTripleShard55Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
