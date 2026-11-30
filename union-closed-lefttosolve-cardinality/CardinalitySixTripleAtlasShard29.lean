import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard116Trace : SixTripleTrace :=
  .forceUnion 2 8 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2)))))) (.forceUnion 8 18 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 2 7
  (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.split 17 (.forceScore 0 11 (.badScore 1)) (.forceUnion 8 17 (.badScore
  2))))))))) (.forceUnion 2 9 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 12
  (.split 17 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))) (.forceUnion 8 17 (.badScore 2))) (.forceUnion 2
  12 (.badScore 1))))))))) (.forceUnion 6 8 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 6 18
  (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 2 17
  (.forceUnion 8 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 13 (.badScore 2)))) (.forceUnion
  6 18 (.badScore 2)))))) (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11
  (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))) (.forceUnion 2 17 (.forceUnion 8 17
  (.forceScore 1 7 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))))))
  (.forceUnion 2 9 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 12 (.split 17
  (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))) (.forceUnion 8 17 (.forbidScore 1 13
  (.badScore 2)))) (.forceUnion 9 12 (.badScore 1)))))))))))

theorem sixTripleShard116 : UpperAtlasSound sixTripleRawAtlas 3900735749 65594 :=
  upperAtlas_from_check _ _ _ sixTripleShard116Trace (by decide +kernel)

def sixTripleShard117Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 8 (.forceUnion 5 8 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18
  (.forbidScore 1 11 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))))) (.forceUnion 8 18
  (.forbidScore 1 11 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forceScore 2 11 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 2 9
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 12 (.split 17 (.forbidScore 1 14 (.forceScore 1 18
  (.forceUnion 8 18 (.badScore 1)))) (.forceUnion 8 17 (.forbidScore 1 14 (.badScore 2)))) (.forceUnion 2 12
  (.badScore 1)))))))) (.forceUnion 6 8 (.split 9 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 18
  (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 0 11
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))) (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 2 9 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 8 18 (.badScore
  1)))))))))))))))

theorem sixTripleShard117 : UpperAtlasSound sixTripleRawAtlas 3900735781 65562 :=
  upperAtlas_from_check _ _ _ sixTripleShard117Trace (by decide +kernel)

def sixTripleShard118Trace : SixTripleTrace :=
  .forceUnion 2 8 (.forceUnion 3 8 (.split 6 (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.badScore 2)))))))
  (.forceUnion 3 18 (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 2 17 (.forceUnion 8 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore
  2)))) (.forceUnion 8 18 (.badScore 2)))))) (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 1 22 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))) (.forceUnion
  8 17 (.forbidScore 1 13 (.badScore 2)))))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 20 (.badScore
  2)))) (.forceUnion 8 18 (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 1
  7 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))))) (.forceUnion 2 12
  (.forceUnion 9 12 (.badScore 1))))) (.forceUnion 3 6 (.forceUnion 6 8 (.split 9 (.split 12 (.split 17 (.split 18
  (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 0))))))
  (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2)))))))
  (.forceUnion 2 17 (.forceUnion 8 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 2 20 (.badScore
  2)))) (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 2))))))) (.split 17 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 1 22 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 8 18 (.forbidScore 0 20 (.badScore 1))))))))
  (.forceUnion 2 17 (.forceUnion 8 17 (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 0 13
  (.forbidScore 0 20 (.badScore 1))) (.forceUnion 8 18 (.badScore 2))))))))) (.split 12 (.split 17 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 8 20 (.badScore
  0)))) (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 8
  17 (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2)))
  (.forceUnion 8 18 (.badScore 2)))))))) (.forceUnion 9 12 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 8 17
  (.badScore 1)))))))))))

theorem sixTripleShard118 : UpperAtlasSound sixTripleRawAtlas 3900735757 65586 :=
  upperAtlas_from_check _ _ _ sixTripleShard118Trace (by decide +kernel)

def sixTripleShard119Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 8 (.forceUnion 3 8 (.forceUnion 5 8 (.split 6 (.split 9 (.split 12 (.split 17
  (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.forceUnion 5 20 (.badScore
  0)))))) (.forceUnion 3 18 (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 2 20 (.badScore
  2))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.split 18 (.forbidScore 1 14 (.forceScore 1 20
  (.badScore 2))) (.forceUnion 8 18 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 1 22 (.forceScore 0 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 8 18 (.badScore 1))))))))))
  (.split 12 (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1 14
  (.forceScore 1 20 (.forceUnion 8 20 (.badScore 0)))) (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20
  (.badScore 2)))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 22 (.split 18
  (.forbidScore 1 14 (.forceScore 1 20 (.badScore 2))) (.forceUnion 8 18 (.badScore 2)))))))) (.forceUnion 2 12
  (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 6 8
  (.split 9 (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 3 18
  (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 8 18 (.badScore
  2)))))))) (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))) (.split 12 (.split 17
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 18 (.forceUnion 8 18 (.forbidScore 0 20
  (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 22 (.split 18
  (.forbidScore 0 20 (.badScore 1)) (.forceUnion 8 18 (.forceScore 1 20 (.badScore 2))))))))) (.split 17
  (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore
  1)))))))))))))))

theorem sixTripleShard119 : UpperAtlasSound sixTripleRawAtlas 3900735789 65554 :=
  upperAtlas_from_check _ _ _ sixTripleShard119Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
