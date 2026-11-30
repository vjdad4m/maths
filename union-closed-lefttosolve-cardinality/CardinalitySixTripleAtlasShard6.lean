import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard24Trace : SixTripleTrace :=
  .forceUnion 2 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.badScore 1))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10 (.forceScore
  2 7 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 1)))) (.forceUnion 10 16 (.badScore 1)))))) (.forceUnion 6 16
  (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 0)))))
  (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16
  (.badScore 0)))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion
  2 12 (.forceUnion 9 12 (.badScore 0))))) (.forceUnion 6 10 (.forceUnion 10 16 (.badScore 1))))))))) (.forceUnion 2
  5 (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12
  (.badScore 0)))) (.forceUnion 10 16 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 5 12
  (.badScore 0))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion
  2 12 (.badScore 0))) (.forceUnion 10 16 (.badScore 1))))))) (.forceUnion 6 16 (.split 9 (.forceScore 0 10
  (.forceUnion 6 10 (.badScore 0))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.forceScore 0 10
  (.forceUnion 6 10 (.badScore 0))))))))))))

theorem sixTripleShard24 : UpperAtlasSound sixTripleRawAtlas 3900801028 283 :=
  upperAtlas_from_check _ _ _ sixTripleShard24Trace (by decide +kernel)

def sixTripleShard25Trace : SixTripleTrace :=
  .forceUnion 2 16 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 3 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1)))))))) (.forceUnion 2 9
  (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9 12 (.badScore
  1))))) (.forceUnion 10 16 (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 3 6 (.forceUnion 6
  16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 0)))))
  (.forceUnion 3 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2)))))))
  (.forceUnion 2 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 9 12 (.forceUnion
  12 16 (.badScore 0))))) (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 1 13 (.badScore 2)))))))))))
  (.forceUnion 2 5 (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  2 12 (.forceUnion 5 12 (.badScore 0))))) (.forceUnion 3 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 2 12
  (.forceUnion 5 12 (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 0)))) (.forceUnion 10 16
  (.forbidScore 1 14 (.badScore 2)))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0
  13 (.badScore 2))) (.forceUnion 3 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 0 13 (.badScore 2))))))
  (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 14 (.badScore 2)) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 0 17 (.badScore 2)))))))))))))))

theorem sixTripleShard25 : UpperAtlasSound sixTripleRawAtlas 3900801036 275 :=
  upperAtlas_from_check _ _ _ sixTripleShard25Trace (by decide +kernel)

def sixTripleShard26Trace : SixTripleTrace :=
  .forceUnion 2 8 (.split 5 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11
  (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))) (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 11
  (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 8 17 (.badScore 2)))) (.forceUnion 2 12 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 2 17 (.badScore 2)))))))) (.forceUnion 2 9
  (.forceScore 1 7 (.forbidScore 1 12 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 2 17
  (.badScore 2))))))))) (.forceUnion 6 8 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forceScore 0
  11 (.badScore 1))) (.forceUnion 6 18 (.forceUnion 8 18 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))))))
  (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2)))))))
  (.split 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 0 13 (.badScore 2)))))))) (.forceUnion 2 9 (.forceScore 1 7 (.forbidScore 1 12
  (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 8 17 (.badScore 1))))))))))) (.forceUnion 2 5
  (.forceUnion 5 8 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.badScore 1))
  (.forceUnion 8 18 (.forbidScore 1 11 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.badScore 2))))) (.forceUnion 2 12 (.forceScore 0 11 (.badScore 1)))) (.forceUnion 2 9
  (.forbidScore 1 12 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17
  (.badScore 1))))))))) (.forceUnion 6 8 (.split 9 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 5 17 (.badScore 0))))) (.forceUnion 2 9 (.forbidScore 1 12 (.forceScore 1 17 (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1)))))))))))))

theorem sixTripleShard26 : UpperAtlasSound sixTripleRawAtlas 3900735748 65563 :=
  upperAtlas_from_check _ _ _ sixTripleShard26Trace (by decide +kernel)

def sixTripleShard27Trace : SixTripleTrace :=
  .forceUnion 2 8 (.forceUnion 3 8 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.badScore 2)))))) (.forceUnion 3 18
  (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 8 17
  (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 7
  (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 8 17 (.badScore 1)))))))) (.split 12 (.split
  17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 8 18
  (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2))))))) (.forceUnion 2 12 (.badScore 1)))) (.forceUnion 3 6 (.forceUnion 6 8 (.split 9 (.split 12
  (.split 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.badScore 0)))))
  (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 2 17
  (.forceUnion 8 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2))) (.forceUnion 6 18 (.badScore
  2)))))) (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18
  (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 8 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 6 18
  (.badScore 2)))))))) (.split 12 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6
  18 (.forceUnion 8 18 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 8 17 (.forbidScore 1 13 (.forceScore 1 18
  (.forceUnion 6 18 (.badScore 2))))))) (.forceUnion 9 12 (.badScore 1))))))))

theorem sixTripleShard27 : UpperAtlasSound sixTripleRawAtlas 3900735756 65587 :=
  upperAtlas_from_check _ _ _ sixTripleShard27Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
