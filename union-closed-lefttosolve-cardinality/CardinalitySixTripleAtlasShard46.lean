import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard184Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 0 28 (.covered)))))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.split 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2))) (.split 13 (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.badScore 1)))
  (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21
  (.badScore 1))))))))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceUnion 6 18 (.split 20 (.split 24
  (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.forbidScore 0 21 (.forceScore 0 25 (.badScore 2))))))
  (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 2)))) (.forceUnion 1 20 (.badScore 0)))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 2))))
  (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14
  (.badScore 2))))))))) (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 5 17 (.badScore 0))))))))

theorem sixTripleShard184 : UpperAtlasSound sixTripleRawAtlas 3900735599 67344 :=
  upperAtlas_from_check _ _ _ sixTripleShard184Trace (by decide +kernel)

def sixTripleShard185Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))
  (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.split 20 (.split 24 (.forbidScore 0 13 (.forbidScore 0 21 (.forceScore 0 25
  (.forbidScore 0 28 (.covered))))) (.forceUnion 1 24 (.forbidScore 1 13 (.badScore 2)))) (.forceUnion 1 20
  (.badScore 0))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.split 20 (.split 24 (.forbidScore 0 13
  (.forbidScore 0 22 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 0 28 (.covered)))))) (.forceUnion 1 24
  (.forceUnion 2 24 (.forbidScore 1 13 (.badScore 2))))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18
  (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 0 20 (.forceScore 0 24 (.badScore 2)))))))))) (.forceUnion 1 12
  (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 5
  17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))))))

theorem sixTripleShard185 : UpperAtlasSound sixTripleRawAtlas 3900736623 66320 :=
  upperAtlas_from_check _ _ _ sixTripleShard185Trace (by decide +kernel)

def sixTripleShard186Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split
  24 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))
  (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18
  (.forceUnion 6 18 (.split 20 (.split 24 (.forbidScore 0 14 (.forbidScore 0 21 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 0 28 (.covered)))))) (.forceUnion 1 24 (.forceUnion 2 24 (.forbidScore 1 14 (.badScore 2)))))
  (.forceUnion 1 20 (.badScore 0)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.split 20
  (.split 24 (.forbidScore 0 14 (.forbidScore 0 22 (.forceScore 0 26 (.forbidScore 0 28 (.covered))))) (.forceUnion
  2 24 (.forbidScore 1 14 (.badScore 2)))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18 (.forceScore 2 14
  (.forbidScore 0 20 (.forceScore 0 24 (.badScore 2)))))))))) (.forceUnion 2 12 (.split 17 (.forceScore 0 18
  (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.split 20 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1)))) (.forceUnion 1 20 (.badScore
  0))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18 (.split 20 (.forceScore 1 21 (.forceScore 0 24
  (.badScore 1))) (.forceUnion 1 20 (.badScore 0))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.split 18 (.split 20 (.forceScore 1 22 (.forceScore 0 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 0)))
  (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 2 20 (.forbidScore 1 24 (.forbidScore 0 28 (.covered)))))))))))
  (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 6 18
  (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 20 (.badScore
  1))))))))))))))

theorem sixTripleShard186 : UpperAtlasSound sixTripleRawAtlas 3900736111 65808 :=
  upperAtlas_from_check _ _ _ sixTripleShard186Trace (by decide +kernel)

def sixTripleShard187Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 16 (.forceUnion 2 16 (.forceUnion 1 18 (.split 5 (.split 6 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16
  (.badScore 2))))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2))))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2))))))
  (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.badScore 1))))))))))
  (.forceUnion 1 6 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion
  6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 1)))))))))))))
  (.forceUnion 2 5 (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2
  12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 5 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))) (.forceUnion
  10 16 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1)))))))))) (.forceUnion 6 16 (.split 9
  (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.badScore 0))))) (.forceUnion
  1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore
  0)))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 2 12
  (.forceUnion 12 16 (.badScore 0)))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16
  (.badScore 2))))))))))))))))))

theorem sixTripleShard187 : UpperAtlasSound sixTripleRawAtlas 3900801031 272 :=
  upperAtlas_from_check _ _ _ sixTripleShard187Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
