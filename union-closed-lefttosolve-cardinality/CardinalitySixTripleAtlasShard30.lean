import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard120Trace : SixTripleTrace :=
  .forceUnion 2 8 (.forceUnion 2 16 (.forceUnion 8 16 (.forceUnion 2 24 (.split 3 (.split 5 (.split 6 (.split 9
  (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2)))) (.forceUnion 2 9 (.forceUnion 9 16
  (.badScore 1)))) (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1
  13 (.badScore 2)))) (.forceUnion 2 9 (.forceUnion 9 16 (.badScore 1))))))) (.forceUnion 2 5 (.forceUnion 5 8
  (.forceUnion 5 16 (.split 6 (.split 9 (.forceScore 2 11 (.forbidScore 1 14 (.badScore 2))) (.forceUnion 2 9
  (.forceUnion 9 16 (.badScore 1)))) (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forceScore 0 11 (.forbidScore 0
  12 (.badScore 2))) (.forceUnion 2 9 (.forceUnion 9 16 (.badScore 1))))))))))) (.forceUnion 3 8 (.forceUnion 3 16
  (.split 5 (.split 6 (.split 9 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore
  1))))) (.forceUnion 9 16 (.forceScore 1 7 (.forbidScore 1 12 (.badScore 2))))) (.forceUnion 3 6 (.forceUnion 6 8
  (.forceUnion 6 16 (.split 9 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 9 16 (.forbidScore 1
  12 (.badScore 2)))))))) (.forceUnion 2 5 (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.split 9 (.forceScore 2 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1)))) (.forceUnion 9 16 (.forbidScore 1 12 (.badScore 2))))
  (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))) (.forceUnion 9
  16 (.forbidScore 1 12 (.badScore 2)))))))))))))))))

theorem sixTripleShard120 : UpperAtlasSound sixTripleRawAtlas 3900801285 18 :=
  upperAtlas_from_check _ _ _ sixTripleShard120Trace (by decide +kernel)

def sixTripleShard121Trace : SixTripleTrace :=
  .forceUnion 2 4 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 4 18 (.forbidScore 0 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceScore 2 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.split 17 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4 17 (.badScore
  2))))))))) (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0
  13 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.split 18
  (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 4 18 (.badScore 2))))))
  (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.forceUnion
  2 17 (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 7 (.forbidScore 0 13
  (.badScore 2)))))))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 7 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 4 18
  (.forbidScore 0 7 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 2 7 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 1 7
  (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 1 7 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0)))))))) (.forceScore 1 7 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1))))))))))

theorem sixTripleShard121 : UpperAtlasSound sixTripleRawAtlas 3900735509 65834 :=
  upperAtlas_from_check _ _ _ sixTripleShard121Trace (by decide +kernel)

def sixTripleShard122Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 2 5 (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.split 12 (.split 17 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))) (.forceUnion 4 17
  (.badScore 2))) (.forceUnion 2 12 (.badScore 0))))))) (.forceUnion 4 10 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 4 18
  (.badScore 0)))) (.forceUnion 4 17 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 5 12 (.badScore 0)))))))))
  (.forceUnion 2 9 (.forceUnion 4 9 (.split 10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.split 12
  (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 4 17 (.forbidScore
  0 14 (.badScore 2)))) (.forceUnion 2 12 (.badScore 0)))))) (.forceUnion 4 10 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forbidScore 1 12 (.forceScore 1 17 (.forceUnion 4 17 (.forceScore 0 18 (.forceUnion 4 18
  (.badScore 0)))))))))))))))

theorem sixTripleShard122 : UpperAtlasSound sixTripleRawAtlas 3900735541 65802 :=
  upperAtlas_from_check _ _ _ sixTripleShard122Trace (by decide +kernel)

def sixTripleShard123Trace : SixTripleTrace :=
  .forceUnion 2 4 (.clash 6)

theorem sixTripleShard123 : UpperAtlasSound sixTripleRawAtlas 3900735517 65890 :=
  upperAtlas_from_check _ _ _ sixTripleShard123Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
