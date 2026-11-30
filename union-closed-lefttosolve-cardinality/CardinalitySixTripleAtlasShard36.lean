import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard144Trace : SixTripleTrace :=
  .forceUnion 1 16 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 10 16
  (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12 (.forceUnion 12 16 (.badScore 1)))))))))
  (.forceUnion 3 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12
  16 (.badScore 2))))) (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1)))))))))
  (.forceUnion 1 6 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 6 12 (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 3 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 6 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion
  6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.badScore 1)))))))))))) (.forceUnion 3 5 (.forceUnion
  5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16
  (.badScore 2))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12
  (.forceUnion 12 16 (.badScore 2)))))))) (.forceUnion 3 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 10 12
  (.badScore 1))))))))) (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12
  (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12
  (.badScore 0))))))) (.forceUnion 3 9 (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 12 (.forceUnion
  6 12 (.badScore 0))) (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 12 16 (.badScore
  0))))))))))))))))

theorem sixTripleShard144 : UpperAtlasSound sixTripleRawAtlas 3900801035 276 :=
  upperAtlas_from_check _ _ _ sixTripleShard144Trace (by decide +kernel)

def sixTripleShard145Trace : SixTripleTrace :=
  .forceUnion 1 8 (.split 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2)))))) (.forceUnion 1 18 (.forceUnion 8 18
  (.forceScore 1 7 (.forbidScore 1 11 (.badScore 2)))))) (.forceUnion 8 17 (.split 18 (.forceScore 1 7 (.forbidScore
  1 11 (.forbidScore 1 13 (.badScore 2)))) (.forceUnion 1 18 (.badScore 2))))) (.forceUnion 1 12 (.forceScore 1 7
  (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 17 (.forceScore 0 11 (.badScore 1)) (.forceUnion 8
  17 (.badScore 2))))))))) (.forceUnion 1 10 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.split 12 (.split 17 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))) (.forceUnion 8 17 (.badScore 2)))
  (.forceUnion 1 12 (.badScore 1))))))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.split 12 (.split 17 (.split
  18 (.forbidScore 1 11 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 11 (.badScore 2)))))) (.forceUnion 8 17 (.split 18
  (.forbidScore 1 11 (.forbidScore 1 13 (.forceScore 1 19 (.badScore 2)))) (.forceUnion 1 18 (.forceUnion 6 18
  (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11 (.forceScore 0 17
  (.forceUnion 8 17 (.badScore 1)))))))) (.forceUnion 1 10 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.split 12 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))) (.forceUnion 8 17
  (.forbidScore 1 13 (.badScore 2)))) (.forceUnion 1 12 (.badScore 1)))))))))))

theorem sixTripleShard145 : UpperAtlasSound sixTripleRawAtlas 3900735747 65596 :=
  upperAtlas_from_check _ _ _ sixTripleShard145Trace (by decide +kernel)

def sixTripleShard146Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 5 8 (.split 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 11 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 1 18
  (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 5 17
  (.forceUnion 8 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion
  1 18 (.badScore 2)))))) (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11
  (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 8 18 (.badScore 1)))))))) (.forceUnion 5 17 (.forceUnion 8 17
  (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 22 (.forceScore 0 11 (.forbidScore 0 14 (.badScore 2))))))))))
  (.forceUnion 1 10 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 12 (.split 17
  (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))) (.forceUnion 8 17 (.forbidScore 1 14
  (.badScore 2)))) (.forceUnion 10 12 (.badScore 1))))))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.split 12
  (.split 17 (.forceScore 0 11 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0))))) (.forceUnion
  5 17 (.forceUnion 8 17 (.forceScore 0 11 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore
  0)))))))) (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 5 17 (.badScore 0))))) (.forceUnion 1 10 (.forceScore 1
  19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 8 17 (.forceScore 0 18
  (.forceUnion 8 18 (.badScore 1)))))))))))))))

theorem sixTripleShard146 : UpperAtlasSound sixTripleRawAtlas 3900735779 65564 :=
  upperAtlas_from_check _ _ _ sixTripleShard146Trace (by decide +kernel)

def sixTripleShard147Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 3 8 (.split 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2)))))))
  (.forceUnion 1 18 (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))))))
  (.forceUnion 3 17 (.forceUnion 8 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore
  2)))) (.forceUnion 8 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 1 22 (.split 17 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))) (.forceUnion
  8 17 (.forbidScore 1 14 (.badScore 2)))))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 20 (.badScore
  2)))) (.forceUnion 8 18 (.forbidScore 1 13 (.badScore 2)))))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1
  7 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))))) (.forceUnion 1 12
  (.forceUnion 10 12 (.badScore 1))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 6 20 (.badScore 0))))))
  (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2)))))))
  (.forceUnion 3 17 (.forceUnion 8 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 1 20 (.badScore
  2)))) (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 2))))))) (.forceUnion 1 12 (.forceScore 1 19 (.forceScore 1
  21 (.forceScore 1 22 (.forceScore 0 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 8 18 (.badScore
  1)))))))))) (.split 12 (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 18 (.forbidScore 1
  13 (.forceScore 1 20 (.forceUnion 8 20 (.badScore 0)))) (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20
  (.badScore 2)))))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 21 (.forceScore 1 22 (.split 18
  (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2))) (.forceUnion 8 18 (.badScore 2)))))))) (.forceUnion 1 12
  (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 1)))))))))))

theorem sixTripleShard147 : UpperAtlasSound sixTripleRawAtlas 3900735755 65588 :=
  upperAtlas_from_check _ _ _ sixTripleShard147Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
