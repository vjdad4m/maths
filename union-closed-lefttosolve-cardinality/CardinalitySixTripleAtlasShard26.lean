import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard104Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 2 24 (.badScore 2))) (.forceUnion 2 20 (.badScore 0))))
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 2)))) (.forceUnion 2 12 (.forceUnion 5 12 (.badScore 0)))) (.split
  12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20
  (.badScore 0))) (.forceUnion 10 18 (.split 20 (.split 24 (.split 11 (.forbidScore 0 13 (.badScore 2))
  (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forbidScore 1 11 (.badScore 2))) (.forceUnion 2 20
  (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 2 12 (.forceUnion 5 12 (.forceScore 0 11 (.forceScore 0 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12
  (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.split 20
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))) (.forceUnion 2 20 (.badScore 0))))
  (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.badScore 2))))) (.forceUnion 2 12 (.forceScore 0 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0)))))) (.split 12 (.split 17 (.forbidScore 1 14 (.forceScore 1 18
  (.forceUnion 10 18 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forbidScore 1 14
  (.badScore 2)))))) (.forceUnion 2 12 (.badScore 1)))))))

theorem sixTripleShard104 : UpperAtlasSound sixTripleRawAtlas 3900735525 65882 :=
  upperAtlas_from_check _ _ _ sixTripleShard104Trace (by decide +kernel)

def sixTripleShard105Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 2 12 (.badScore 0))) (.forceUnion 6 10 (.split 12 (.split 17
  (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 5 12
  (.badScore 0))))) (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 2 12 (.badScore 0))) (.forceUnion 6 10 (.split 12 (.split 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17
  (.badScore 0))))))))))

theorem sixTripleShard105 : UpperAtlasSound sixTripleRawAtlas 3900735589 65818 :=
  upperAtlas_from_check _ _ _ sixTripleShard105Trace (by decide +kernel)

def sixTripleShard106Trace : SixTripleTrace :=
  .split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.split 11 (.forceScore 2 13 (.forbidScore 0 14
  (.badScore 2))) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.split 11 (.forbidScore 0 13 (.forbidScore
  0 14 (.badScore 2))) (.split 13 (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.badScore 1))) (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))))
  (.forceUnion 2 24 (.forceScore 1 7 (.forbidScore 1 11 (.badScore 2))))) (.forceUnion 2 20 (.forceScore 2 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 3 18 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))) (.forceUnion 2 17
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 2 20
  (.forceScore 1 21 (.badScore 2)))))))))) (.forceUnion 2 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7
  (.forceScore 0 11 (.badScore 1))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 3 18 (.split 20 (.split 24
  (.split 7 (.forbidScore 1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 21 (.badScore
  1))))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 2))))) (.forceUnion 2 17 (.split 18 (.split
  20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 21
  (.badScore 1))))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 2))) (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))))

theorem sixTripleShard106 : UpperAtlasSound sixTripleRawAtlas 3900735501 67442 :=
  upperAtlas_from_check _ _ _ sixTripleShard106Trace (by decide +kernel)

def sixTripleShard107Trace : SixTripleTrace :=
  .forceUnion 3 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1
  14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 2 20 (.split 24 (.split 7 (.forbidScore 1
  13 (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 2 24 (.badScore 1)))))
  (.forceUnion 3 18 (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2)) (.split 13
  (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))))
  (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2)))))
  (.forceUnion 2 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion
  10 18 (.badScore 1)))))) (.forceUnion 2 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forceScore 1 20
  (.forceUnion 2 20 (.badScore 2))))) (.forceUnion 10 18 (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))))))

theorem sixTripleShard107 : UpperAtlasSound sixTripleRawAtlas 3900736525 66418 :=
  upperAtlas_from_check _ _ _ sixTripleShard107Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
