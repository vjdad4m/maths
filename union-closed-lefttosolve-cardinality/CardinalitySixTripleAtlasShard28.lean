import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard112Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 2 20
  (.badScore 0))) (.forceUnion 3 18 (.split 20 (.split 24 (.split 14 (.split 21 (.forceScore 1 22 (.forceScore 0 25
  (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 21 (.badScore 1)))
  (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.forceUnion 5 20 (.badScore 0)))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 0 20 (.badScore 1))))))))
  (.forceUnion 2 12 (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion
  2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forbidScore 0 20 (.badScore 1))))))))) (.split 12
  (.split 17 (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.forceUnion 5 20
  (.badScore 0)))))) (.forceUnion 3 18 (.forceUnion 10 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 2 20
  (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 1 14
  (.forceScore 1 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 1))))))))))

theorem sixTripleShard112 : UpperAtlasSound sixTripleRawAtlas 3900736045 65874 :=
  upperAtlas_from_check _ _ _ sixTripleShard112Trace (by decide +kernel)

def sixTripleShard113Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24
  (.forceUnion 2 24 (.badScore 1)))))))))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 2 12
  (.forceUnion 5 12 (.badScore 0)))) (.forceUnion 3 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1))))))
  (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21
  (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.forbidScore 0 13
  (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 2 24 (.badScore 1)))))) (.forceUnion 6 18
  (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 5 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17
  (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore
  0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 3
  18 (.forceUnion 6 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.forceUnion 2 24
  (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14
  (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 6 18 (.badScore 2)))))))
  (.forceUnion 2 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 6 10
  (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 3 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 9 17 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore
  2)))))))) (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))))))

theorem sixTripleShard113 : UpperAtlasSound sixTripleRawAtlas 3900735597 65810 :=
  upperAtlas_from_check _ _ _ sixTripleShard113Trace (by decide +kernel)

def sixTripleShard114Trace : SixTripleTrace :=
  .forceUnion 2 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1)))))))) (.forceUnion 2 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9 12 (.badScore 1))))) (.forceUnion
  10 16 (.forceScore 1 7 (.forbidScore 1 12 (.badScore 2)))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore
  2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))))))
  (.forceUnion 2 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9
  12 (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 1 7 (.forbidScore 1 12
  (.badScore 2))))))))))) (.forceUnion 2 5 (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 5 12 (.badScore 0))))) (.forceUnion 10 16 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 5 12 (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 2 9
  (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore
  0)))) (.forceUnion 10 16 (.forbidScore 1 12 (.badScore 2)))))))) (.forceUnion 6 16 (.split 9 (.split 10
  (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 0 11
  (.forbidScore 0 12 (.badScore 2)))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forbidScore
  0 12 (.badScore 2)) (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 0 12 (.badScore 2))))))))))))))

theorem sixTripleShard114 : UpperAtlasSound sixTripleRawAtlas 3900801029 282 :=
  upperAtlas_from_check _ _ _ sixTripleShard114Trace (by decide +kernel)

def sixTripleShard115Trace : SixTripleTrace :=
  .forceUnion 2 16 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 3 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9 12 (.forceUnion
  12 16 (.badScore 1)))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.badScore
  1))))))))) (.forceUnion 3 6 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 3 10 (.forceUnion 6 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 9 12 (.badScore 1)))))))))))) (.forceUnion 2 5 (.forceUnion 5 16
  (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 5 12
  (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 3 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 2 12
  (.forceUnion 5 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))) (.forceUnion 10 16 (.forceScore
  2 12 (.forceUnion 2 12 (.badScore 1))))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore
  2 12 (.forceUnion 2 12 (.badScore 0)))) (.forceUnion 3 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 5 12 (.badScore 0))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore
  2 12 (.forceUnion 2 12 (.badScore 0))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16
  (.badScore 0))))))))))))))))

theorem sixTripleShard115 : UpperAtlasSound sixTripleRawAtlas 3900801037 274 :=
  upperAtlas_from_check _ _ _ sixTripleShard115Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
