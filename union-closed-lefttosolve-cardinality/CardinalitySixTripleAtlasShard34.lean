import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard136Trace : SixTripleTrace :=
  .forceUnion 3 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 1 20 (.split 24 (.split 7
  (.forbidScore 1 13 (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 1 24
  (.badScore 1))))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2)) (.split 13
  (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 9 17
  (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 18 (.badScore 2)))))))) (.forceUnion 1 12
  (.split 17 (.forceScore 1 7 (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 1 18 (.forceScore 1 20 (.forceUnion
  1 20 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 9 17 (.forceScore 1 7 (.forbidScore 1 14 (.forceScore 1 18
  (.badScore 2))))))))) (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2))))))) (.forceUnion 1 18 (.forceUnion 10 18
  (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 9 17
  (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forceUnion 10 18 (.badScore
  2)))))) (.forceUnion 1 12 (.forceUnion 10 12 (.badScore 1)))))

theorem sixTripleShard136 : UpperAtlasSound sixTripleRawAtlas 3900736011 65908 :=
  upperAtlas_from_check _ _ _ sixTripleShard136Trace (by decide +kernel)

def sixTripleShard137Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 1 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2)))))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 2 11
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 3 17 (.split 18 (.split 20 (.split 24
  (.split 11 (.forbidScore 0 13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22
  (.forceScore 0 25 (.badScore 1))))) (.forbidScore 0 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 6 18
  (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 6 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 3 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))))) (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split
  17 (.split 18 (.split 20 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore
  1))))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forceScore 2 13
  (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 3 17 (.split 18 (.split 20 (.split 24 (.split 13 (.split 21
  (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))
  (.forbidScore 0 21 (.badScore 1))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 6 20
  (.badScore 0)))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))) (.forceUnion 1 12 (.split 17 (.forceScore
  0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 3 17 (.split 18 (.forbidScore 0 20
  (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1))))))))))))

theorem sixTripleShard137 : UpperAtlasSound sixTripleRawAtlas 3900735563 66356 :=
  upperAtlas_from_check _ _ _ sixTripleShard137Trace (by decide +kernel)

def sixTripleShard138Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 3 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 13
  (.split 14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.forceUnion 6 20 (.badScore 0)))) (.forceUnion 1 18 (.forceUnion 6 18 (.split 20 (.split 24
  (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 14
  (.forbidScore 0 21 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20
  (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 9 17 (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2
  14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))) (.forbidScore 1 13
  (.badScore 2))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 1 12
  (.forceUnion 6 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 3
  17 (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 6 18 (.forbidScore 0 20 (.badScore 1)))))))))) (.forceUnion 6
  10 (.split 12 (.split 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20
  (.forceUnion 6 20 (.badScore 0)))))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 1 13
  (.forceScore 1 20 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 9 17 (.split 18 (.forbidScore 1 13
  (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2)))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))))
  (.forceUnion 1 12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 9 17 (.badScore 1)))))))))

theorem sixTripleShard138 : UpperAtlasSound sixTripleRawAtlas 3900736075 65844 :=
  upperAtlas_from_check _ _ _ sixTripleShard138Trace (by decide +kernel)

def sixTripleShard139Trace : SixTripleTrace :=
  .forceUnion 3 5 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))))
  (.forceUnion 1 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.forbidScore 1 13 (.forbidScore 1 14 (.badScore
  2)))))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 11 (.forbidScore 0 13
  (.badScore 2)) (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1))))) (.forbidScore 0 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))) (.forceUnion
  1 24 (.badScore 2))) (.forceUnion 1 20 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceScore 2 11
  (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 1 12 (.split 17
  (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 1 18 (.forbidScore 0 20 (.forbidScore 0 21
  (.forbidScore 0 22 (.badScore 1)))))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceScore 0 11 (.forbidScore 0 14
  (.forceScore 0 18 (.badScore 2)))))))))

theorem sixTripleShard139 : UpperAtlasSound sixTripleRawAtlas 3900735531 67412 :=
  upperAtlas_from_check _ _ _ sixTripleShard139Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
