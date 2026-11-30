import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard16Trace : SixTripleTrace :=
  .forceUnion 3 4 (.forceUnion 3 8 (.forceUnion 4 8 (.split 5 (.split 6 (.split 9 (.split 10 (.split 17 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))))) (.forceUnion 3 18
  (.forceUnion 4 18 (.forceUnion 8 18 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17
  (.badScore 2))))) (.forceUnion 4 10 (.forbidScore 1 13 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 4 9 (.forbidScore 1 10 (.forbidScore 1 14 (.forceScore 1 17
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.badScore 1))))))))) (.forceUnion 6 8 (.split 9 (.split 10
  (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))) (.split 17
  (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17
  (.forceUnion 4 17 (.forceUnion 8 17 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 4 9
  (.forbidScore 1 10 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 5 8
  (.split 6 (.split 9 (.split 10 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore
  0))))) (.forceUnion 4 10 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))) (.split 10
  (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion
  3 17 (.forceUnion 4 17 (.forceUnion 8 17 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 4
  10 (.badScore 1)))) (.forceUnion 6 8 (.forceScore 0 9 (.forceScore 0 10 (.forceScore 0 17 (.forceUnion 3 17
  (.forceUnion 4 17 (.badScore 0))))))))))))

theorem sixTripleShard16 : UpperAtlasSound sixTripleRawAtlas 3900735768 65543 :=
  upperAtlas_from_check _ _ _ sixTripleShard16Trace (by decide +kernel)

def sixTripleShard17Trace : SixTripleTrace :=
  .forceUnion 4 8 (.forceUnion 4 16 (.forceUnion 8 16 (.forceUnion 4 24 (.split 3 (.split 5 (.split 6 (.split 9
  (.forceScore 2 7 (.forceScore 2 10 (.forceUnion 4 10 (.badScore 1)))) (.forceUnion 4 9 (.badScore 1)))
  (.forceUnion 6 8 (.forceUnion 6 16 (.forbidScore 0 7 (.forceScore 0 9 (.badScore 1)))))) (.forceUnion 5 8
  (.forceUnion 5 16 (.forbidScore 0 6 (.forbidScore 0 7 (.forceScore 0 9 (.badScore 1))))))) (.forceUnion 3 4
  (.forceUnion 3 8 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.forceScore 2 10 (.forceUnion 4 10 (.badScore
  1))) (.forceUnion 4 9 (.badScore 1))) (.forceUnion 6 8 (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 4 9
  (.badScore 0)))))) (.forceUnion 5 8 (.forceUnion 5 16 (.forbidScore 0 6 (.forceScore 0 9 (.forceUnion 9 16
  (.badScore 1))))))))))))))

theorem sixTripleShard17 : UpperAtlasSound sixTripleRawAtlas 3900801296 7 :=
  upperAtlas_from_check _ _ _ sixTripleShard17Trace (by decide +kernel)

def sixTripleShard18Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 17 (.badScore 2)))))) (.forceUnion 2 12 (.split 17 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 2
  17 (.badScore 2))))) (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13
  (.badScore 2)))) (.forceUnion 10 18 (.badScore 2))) (.forceUnion 2 17 (.badScore 2))) (.forceUnion 2 12
  (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))))))
  (.forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2)))) (.forceUnion 2 17 (.badScore 2))) (.forceUnion 2 12 (.forceUnion 9 12 (.badScore 1))))
  (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 12 (.forceUnion 2 12
  (.badScore 1)))))))))) (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 6 18 (.badScore 2))) (.forceUnion 2 17 (.badScore 2)))
  (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))))
  (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 6 18 (.forceUnion
  10 18 (.badScore 2)))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 0 18
  (.forceUnion 6 18 (.badScore 0)))))))) (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore
  1)))) (.forceUnion 2 17 (.split 18 (.forceScore 0 11 (.forceScore 0 25 (.badScore 1))) (.forceUnion 6 18
  (.forceUnion 10 18 (.badScore 2))))))))) (.forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore
  1 7 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 6 18 (.forceScore 2 7
  (.forbidScore 0 13 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 2)))) (.forceUnion 2 12
  (.forceUnion 9 12 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))))) (.forceUnion 6 10 (.forceScore 1 7
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13 (.forbidUnion 9 12 (.badScore
  2)))))))))))

theorem sixTripleShard18 : UpperAtlasSound sixTripleRawAtlas 3900735492 65851 :=
  upperAtlas_from_check _ _ _ sixTripleShard18Trace (by decide +kernel)

def sixTripleShard19Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 2 17 (.badScore 2))) (.forceUnion 2 12 (.forceUnion 5 12
  (.badScore 0)))) (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 19 (.badScore 2))))) (.forceUnion 10 18 (.forceScore 2 11 (.forbidScore 1 13 (.badScore 2)))))
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 2)))) (.forceUnion 2 12 (.forceUnion 5 12 (.forceScore 0 11
  (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 5 9
  (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceScore 0 19 (.badScore 2))))
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 2)))) (.forceUnion 2 12 (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 5 17 (.badScore 0)))))) (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14
  (.forbidUnion 2 12 (.badScore 2)))))))))) (.split 9 (.split 10 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0
  25 (.forceScore 0 26 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 0))))))) (.forceUnion 6 10 (.forceScore 0 11
  (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 13 (.forbidUnion 5 12 (.badScore 2)))))))))
  (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1
  14 (.forbidUnion 2 12 (.badScore 2)))))) (.forceUnion 6 10 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1))))))))))

theorem sixTripleShard19 : UpperAtlasSound sixTripleRawAtlas 3900735524 65819 :=
  upperAtlas_from_check _ _ _ sixTripleShard19Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
