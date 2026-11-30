import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard132Trace : SixTripleTrace :=
  .forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11
  (.badScore 1))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 7 (.forbidScore
  1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 14 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 24
  (.badScore 1))) (.forceUnion 1 20 (.badScore 2))))) (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 14 (.forceScore 0 18 (.badScore 2)))))))) (.split 17 (.split 18 (.forbidScore 0 7
  (.badScore 1)) (.forceUnion 1 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 1 20
  (.badScore 0))))) (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 1
  18 (.badScore 2))))))) (.forceUnion 1 10 (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 14 (.forceScore 1
  18 (.forceUnion 1 18 (.forceUnion 10 18 (.badScore 1)))))) (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 1 7
  (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2))))))) (.forceUnion 10 12 (.badScore 1)))))

theorem sixTripleShard132 : UpperAtlasSound sixTripleRawAtlas 3900736035 65884 :=
  upperAtlas_from_check _ _ _ sixTripleShard132Trace (by decide +kernel)

def sixTripleShard133Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 1 18 (.badScore 2)))))) (.forceUnion 5 17 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))))) (.forceUnion 1 12 (.badScore 0))) (.forceUnion 1 10 (.forceUnion 6 10
  (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))))
  (.forceUnion 5 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 1 18 (.badScore 2)))))) (.forceUnion 1 12
  (.badScore 0)))))) (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))))) (.forceUnion 5 17 (.forceUnion 9 17
  (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 6 12 (.badScore 0)))
  (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18
  (.badScore 0)))) (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18
  (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 5 17 (.badScore 0)))))))))

theorem sixTripleShard133 : UpperAtlasSound sixTripleRawAtlas 3900735587 65820 :=
  upperAtlas_from_check _ _ _ sixTripleShard133Trace (by decide +kernel)

def sixTripleShard134Trace : SixTripleTrace :=
  .split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.split 11 (.forceScore 2 13 (.forbidScore 0 14
  (.badScore 2))) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.split 11 (.forbidScore 0 13 (.forbidScore
  0 14 (.badScore 2))) (.split 13 (.split 14 (.forbidScore 2 19 (.forbidScore 0 21 (.badScore 1))) (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))))
  (.forceUnion 1 24 (.forceScore 1 7 (.forbidScore 1 11 (.badScore 2))))) (.forceUnion 1 20 (.forceScore 2 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 1 18 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))) (.forceUnion 3 17
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 2 20
  (.forceScore 1 21 (.badScore 2)))))))))) (.forceUnion 1 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7
  (.forceScore 0 11 (.badScore 1))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24
  (.split 7 (.forbidScore 1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 14 (.forbidScore 0 21 (.badScore
  1))))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))))) (.forceUnion 3 17 (.split 18 (.split
  20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 14 (.forbidScore 0 21
  (.badScore 1))))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))) (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 14 (.forbidScore 2 20 (.forceScore 1 21 (.badScore 2))))))))))

theorem sixTripleShard134 : UpperAtlasSound sixTripleRawAtlas 3900735499 67444 :=
  upperAtlas_from_check _ _ _ sixTripleShard134Trace (by decide +kernel)

def sixTripleShard135Trace : SixTripleTrace :=
  .forceUnion 1 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1
  14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 1 20 (.split 24 (.split 7 (.forbidScore 1
  13 (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 1 24 (.badScore 1)))))
  (.forceUnion 1 18 (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 3 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2)) (.split 13
  (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2)))))
  (.forceUnion 1 12 (.forceUnion 10 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 3 17 (.forceScore 1 18
  (.forceUnion 10 18 (.badScore 1)))))))))

theorem sixTripleShard135 : UpperAtlasSound sixTripleRawAtlas 3900736523 66420 :=
  upperAtlas_from_check _ _ _ sixTripleShard135Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
