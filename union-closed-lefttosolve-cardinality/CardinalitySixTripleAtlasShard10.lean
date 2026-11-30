import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard40Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 5 17
  (.forceScore 0 11 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 6 12 (.badScore 0))))
  (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 13 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17
  (.badScore 0))))))))) (.forceUnion 3 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 2)))))) (.forceUnion 6 12 (.forceScore 0 17
  (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 6 18 (.badScore 2)))))))) (.split 17 (.forceScore 0 18
  (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))))))

theorem sixTripleShard40 : UpperAtlasSound sixTripleRawAtlas 3900735594 65813 :=
  upperAtlas_from_check _ _ _ sixTripleShard40Trace (by decide +kernel)

def sixTripleShard41Trace : SixTripleTrace :=
  .forceUnion 1 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7
  (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1))))))) (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore
  2 11 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1))))) (.forceUnion 1 10 (.forceUnion 10 16 (.badScore 1))))))
  (.forceUnion 1 6 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12
  (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12
  (.badScore 0))))))) (.forceUnion 9 16 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 6 12 (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.badScore 1))))))))))
  (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  1 12 (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 10 12 (.badScore 0)))))))) (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 10 16
  (.badScore 1))))))) (.forceUnion 1 6 (.forceUnion 6 16 (.split 9 (.forceScore 0 10 (.forceUnion 1 10 (.forceUnion
  6 10 (.badScore 0)))) (.forceUnion 5 9 (.forceUnion 9 16 (.forceScore 0 10 (.forceUnion 1 10 (.forceUnion 6 10
  (.badScore 0))))))))))))

theorem sixTripleShard41 : UpperAtlasSound sixTripleRawAtlas 3900801026 285 :=
  upperAtlas_from_check _ _ _ sixTripleShard41Trace (by decide +kernel)

def sixTripleShard42Trace : SixTripleTrace :=
  .forceUnion 1 16 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12 (.badScore 1)))))))) (.forceUnion 3 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore
  1))))) (.forceUnion 10 16 (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 1 6 (.forceUnion 6
  16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 6 12 (.badScore 0)))))
  (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16
  (.badScore 0)))))))) (.forceUnion 3 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 6 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 1 13
  (.badScore 2))))))))))) (.forceUnion 3 5 (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12 (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 3 9
  (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 10
  16 (.forbidScore 1 14 (.badScore 2)))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore
  0 13 (.badScore 2))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 0 13 (.badScore 2))))))
  (.forceUnion 3 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 14 (.badScore 2)) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 0 18 (.badScore 2)))))))))))))))

theorem sixTripleShard42 : UpperAtlasSound sixTripleRawAtlas 3900801034 277 :=
  upperAtlas_from_check _ _ _ sixTripleShard42Trace (by decide +kernel)

def sixTripleShard43Trace : SixTripleTrace :=
  .forceUnion 1 8 (.split 5 (.split 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1
  11 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))) (.forceUnion 1 18 (.forceUnion 8 18 (.badScore 2))))
  (.forceUnion 8 17 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 1 12
  (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 8 17 (.badScore 1))))))))
  (.forceUnion 1 10 (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 17
  (.forceUnion 8 17 (.badScore 1))))))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.split 12 (.split 17 (.split
  18 (.forceScore 0 11 (.badScore 1)) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 2)))))
  (.forceUnion 8 17 (.split 18 (.forbidScore 1 11 (.forbidScore 0 13 (.badScore 2))) (.forceUnion 1 18 (.badScore
  2))))) (.forceUnion 1 12 (.forceScore 0 11 (.badScore 1)))) (.forceUnion 1 10 (.forbidScore 1 12 (.forbidScore 1
  13 (.forceScore 1 17 (.forceUnion 8 17 (.badScore 1)))))))))) (.forceUnion 5 8 (.split 6 (.split 10 (.split 12
  (.split 17 (.split 18 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 8 18
  (.forceScore 1 7 (.forbidScore 1 11 (.badScore 2)))))) (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 2 7
  (.forceScore 2 11 (.forbidScore 1 14 (.badScore 2))))))) (.split 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore
  1))) (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))))))) (.forceUnion 1 10
  (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 5 17 (.forceUnion 8 17
  (.badScore 1))))))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.forceScore 0 11 (.forceScore 0 17
  (.forceUnion 5 17 (.badScore 0)))) (.forceUnion 1 10 (.forbidScore 1 12 (.forceScore 1 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.badScore 1))))))))))))

theorem sixTripleShard43 : UpperAtlasSound sixTripleRawAtlas 3900735746 65565 :=
  upperAtlas_from_check _ _ _ sixTripleShard43Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
