import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard84Trace : SixTripleTrace :=
  .forceUnion 5 8 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1))
  (.forceUnion 8 18 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))))) (.forceUnion 5 17 (.forceUnion 8 17
  (.badScore 2)))) (.split 17 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 5 17 (.forceUnion 8 17 (.forbidScore 0 7
  (.badScore 1)))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11
  (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 7
  (.forceScore 1 19 (.badScore 2)))))) (.forceUnion 10 12 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))))))
  (.split 10 (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 11
  (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2))))))) (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 7
  (.forceScore 1 19 (.badScore 2)))))) (.split 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 5
  17 (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))))))) (.forceUnion 9 10 (.forceScore 1 7
  (.forbidScore 1 12 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1))))))))))
  (.forceUnion 5 6 (.forceUnion 6 8 (.split 9 (.forceScore 0 10 (.forceScore 0 11 (.forbidScore 0 12 (.forceScore 0
  17 (.forceUnion 5 17 (.badScore 0)))))) (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forceScore 0 17
  (.forceUnion 5 17 (.badScore 0))))) (.forceUnion 9 10 (.forbidScore 1 12 (.forceScore 1 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.badScore 1)))))))))))

theorem sixTripleShard84 : UpperAtlasSound sixTripleRawAtlas 3900735777 65566 :=
  upperAtlas_from_check _ _ _ sixTripleShard84Trace (by decide +kernel)

def sixTripleShard85Trace : SixTripleTrace :=
  .forceUnion 3 8 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.badScore 2))))) (.forceUnion 3 18 (.forceUnion 8 18 (.badScore 2))))
  (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 2)))) (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1
  21 (.forceScore 1 22 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 7
  (.forceScore 1 21 (.badScore 2))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21
  (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 8 17
  (.forceScore 1 7 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 10 12 (.forceScore 1 7 (.forbidScore 1 13
  (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 1))))))))) (.split 10 (.split 12 (.split 17
  (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 2 13 (.forbidScore 1 14
  (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 7 (.forceScore 1 21 (.badScore 2))))))
  (.forceUnion 9 12 (.forceScore 1 7 (.forbidScore 1 14 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17
  (.badScore 1)))))))) (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1
  18 (.forceUnion 3 18 (.forceUnion 8 18 (.badScore 1))))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 9 12 (.badScore 1)))))

theorem sixTripleShard85 : UpperAtlasSound sixTripleRawAtlas 3900735753 65654 :=
  upperAtlas_from_check _ _ _ sixTripleShard85Trace (by decide +kernel)

def sixTripleShard86Trace : SixTripleTrace :=
  .forceUnion 3 6 (.forceUnion 3 8 (.forceUnion 6 8 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 6 18
  (.forceUnion 8 18 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 2 13 (.forceScore 1 18
  (.badScore 2)))))) (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore
  0))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 21 (.forbidScore 0 13 (.badScore 2))))))) (.split 12
  (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13 (.forceScore 0 18 (.badScore
  2)))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 21 (.forceScore 1 22 (.badScore 2)))))) (.split 17
  (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))))
  (.forceUnion 3 17 (.forceUnion 8 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 6 18 (.badScore 2)))))))))
  (.split 10 (.split 12 (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 13
  (.forceScore 0 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forceScore 1 21 (.forceScore 1 22
  (.badScore 2)))))) (.forceUnion 9 12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 8 17 (.badScore 1))))))
  (.split 12 (.split 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18
  (.badScore 1)))))) (.forceUnion 3 17 (.forceUnion 8 17 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 6 18
  (.badScore 2))))))) (.forceUnion 9 12 (.badScore 1)))))))

theorem sixTripleShard86 : UpperAtlasSound sixTripleRawAtlas 3900735817 65590 :=
  upperAtlas_from_check _ _ _ sixTripleShard86Trace (by decide +kernel)

def sixTripleShard87Trace : SixTripleTrace :=
  .forceUnion 3 5 (.forceUnion 3 8 (.forceUnion 5 8 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 8 18
  (.forbidScore 1 14 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 2)))))
  (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 8 18 (.forbidScore 0 20 (.badScore
  1)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forbidScore 0 14 (.badScore 2))))))) (.split 12
  (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14 (.forceScore 0 18 (.badScore
  2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 10
  12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1)))))))) (.split 10 (.split
  12 (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forbidScore 0 14 (.forceScore 0 18
  (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 22 (.badScore 2))))))
  (.split 17 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion
  3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))))) (.split 12
  (.split 17 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion
  3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2))))))) (.forceUnion 10
  12 (.badScore 1)))))))

theorem sixTripleShard87 : UpperAtlasSound sixTripleRawAtlas 3900735785 65622 :=
  upperAtlas_from_check _ _ _ sixTripleShard87Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
