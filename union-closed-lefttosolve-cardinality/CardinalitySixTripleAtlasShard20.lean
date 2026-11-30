import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard80Trace : SixTripleTrace :=
  .forceUnion 3 5 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 3 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 5 12 (.forceUnion 6 12 (.badScore 0)))) (.forceUnion 3 10
  (.forceUnion 6 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2))))))
  (.forceUnion 5 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0))))))))) (.forceUnion 3 9
  (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18
  (.forceUnion 6 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forbidScore 0 14
  (.badScore 2)))))) (.forceUnion 6 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0))))))
  (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0))))
  (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))))))))

theorem sixTripleShard80 : UpperAtlasSound sixTripleRawAtlas 3900735593 65814 :=
  upperAtlas_from_check _ _ _ sixTripleShard80Trace (by decide +kernel)

def sixTripleShard81Trace : SixTripleTrace :=
  .split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16
  (.badScore 2))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 10 12
  (.badScore 1))))))) (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  9 12 (.badScore 1))))) (.forceUnion 9 10 (.forceUnion 10 16 (.badScore 1)))))) (.forceUnion 6 16 (.split 9 (.split
  10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 6 12 (.badScore 0))))) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))))))))
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 6 12 (.forceUnion 9
  12 (.badScore 0)))))) (.forceUnion 6 10 (.forceUnion 9 10 (.forceUnion 10 16 (.badScore 1))))))))) (.forceUnion 5
  16 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 5 12
  (.badScore 0))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 5 12
  (.forceUnion 10 12 (.badScore 0)))))))) (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 9 10 (.forceUnion 10 16
  (.badScore 1))))))) (.forceUnion 5 6 (.forceUnion 6 16 (.split 9 (.forceScore 0 10 (.forceUnion 6 10 (.badScore
  0))) (.forceUnion 5 9 (.forceUnion 9 16 (.forceScore 0 10 (.forceUnion 6 10 (.badScore 0))))))))))

theorem sixTripleShard81 : UpperAtlasSound sixTripleRawAtlas 3900801025 286 :=
  upperAtlas_from_check _ _ _ sixTripleShard81Trace (by decide +kernel)

def sixTripleShard82Trace : SixTripleTrace :=
  .forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 3 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12
  (.forceUnion 10 12 (.forceUnion 12 16 (.badScore 1)))))))) (.forceUnion 3 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 9 12 (.forceUnion 12 16 (.badScore 1))))) (.forceUnion 10 16
  (.forceScore 1 7 (.forbidScore 1 12 (.badScore 2)))))))) (.forceUnion 3 6 (.forceUnion 6 16 (.split 9 (.split 10
  (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 6 12 (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 3 10
  (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))))) (.forceUnion 3 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 6 12 (.forceUnion 9 12 (.forceUnion 12 16 (.badScore
  0))))) (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 1 12 (.badScore 2))))))))))) (.forceUnion 3 5
  (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 5 12
  (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 3 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 5 12
  (.forceUnion 10 12 (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 3 9 (.forceUnion 5 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 10 16 (.forbidScore 1 12 (.badScore
  2)))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2))) (.forceUnion
  3 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 0 12 (.badScore 2)))))) (.forceUnion 3 9 (.forceUnion 5 9
  (.forceUnion 9 16 (.split 10 (.forbidScore 0 12 (.badScore 2)) (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore
  0 12 (.badScore 2))))))))))))))

theorem sixTripleShard82 : UpperAtlasSound sixTripleRawAtlas 3900801033 278 :=
  upperAtlas_from_check _ _ _ sixTripleShard82Trace (by decide +kernel)

def sixTripleShard83Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0
  13 (.badScore 2)))) (.forceUnion 8 18 (.badScore 2))) (.forceUnion 8 17 (.badScore 2))) (.split 17 (.forceScore 1
  7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 8 17
  (.forceScore 1 7 (.forceScore 1 19 (.badScore 2)))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.badScore 2))))) (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 1 19
  (.badScore 2))))) (.forceUnion 10 12 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 13 (.forceScore 1 17
  (.forceUnion 8 17 (.badScore 1))))))))) (.split 10 (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.badScore 2))))) (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 1 19
  (.badScore 2))))) (.forceUnion 9 12 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 14 (.forceScore 1 17
  (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 8 17 (.badScore 1)))))))))) (.forceUnion 6 8 (.split 9 (.split
  10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 8 18
  (.badScore 2)))) (.forceUnion 8 17 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2))))))
  (.split 17 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 0 11 (.forbidScore 0
  13 (.forceScore 0 18 (.badScore 2)))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1
  21 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 8 17 (.forceScore 1 7
  (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.split 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore
  1))) (.forceUnion 8 17 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13 (.forceScore 0 18 (.badScore
  2))))))))) (.split 10 (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11
  (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 9 12 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))))
  (.forceUnion 9 10 (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 8 17
  (.badScore 1))))))))))

theorem sixTripleShard83 : UpperAtlasSound sixTripleRawAtlas 3900735745 65598 :=
  upperAtlas_from_check _ _ _ sixTripleShard83Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
