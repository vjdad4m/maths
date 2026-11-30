import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard60Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1)))))))))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 2 12
  (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0)))))))) (.forceUnion 1 10
  (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21
  (.forbidUnion 1 20 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18
  (.forbidScore 0 13 (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.split 18 (.forbidScore 0 13 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24
  (.forceUnion 1 24 (.badScore 1)))))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 1 12
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 5 17 (.forceScore 0 18
  (.forceUnion 6 18 (.badScore 0)))))))))))))

theorem sixTripleShard60 : UpperAtlasSound sixTripleRawAtlas 3900735598 66321 :=
  upperAtlas_from_check _ _ _ sixTripleShard60Trace (by decide +kernel)

def sixTripleShard61Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forbidScore 0 14 (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14
  (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 6 18 (.badScore 2)))))))
  (.forceUnion 2 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 17 (.forceUnion 5 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18
  (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18
  (.forbidScore 0 22 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))))) (.split 17
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 9 17 (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 6 18 (.forbidScore 0 20 (.badScore
  1))))))))))))))

theorem sixTripleShard61 : UpperAtlasSound sixTripleRawAtlas 3900736110 65809 :=
  upperAtlas_from_check _ _ _ sixTripleShard61Trace (by decide +kernel)

def sixTripleShard62Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 16 (.forceUnion 2 16 (.forceUnion 1 18 (.split 5 (.split 6 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16
  (.badScore 2))))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1))))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 1))))))
  (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1))))))))) (.forceUnion 1 6
  (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12
  (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 6 10
  (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1)))))))))))) (.forceUnion 2 5 (.forceUnion 5 16
  (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 2 12
  (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 2 12 (.forceUnion 12 16 (.badScore 2)))) (.forceUnion 10 16 (.forceScore
  2 12 (.forceUnion 2 12 (.badScore 1))))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore
  2 12 (.forceUnion 1 12 (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12
  (.forceUnion 1 12 (.badScore 0))))))) (.forceUnion 2 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore
  2 12 (.forceUnion 2 12 (.badScore 0))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16
  (.badScore 0))))))))))))))))))

theorem sixTripleShard62 : UpperAtlasSound sixTripleRawAtlas 3900801030 273 :=
  upperAtlas_from_check _ _ _ sixTripleShard62Trace (by decide +kernel)

def sixTripleShard63Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard63 : UpperAtlasSound sixTripleRawAtlas 3900735750 65561 :=
  upperAtlas_from_check _ _ _ sixTripleShard63Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
