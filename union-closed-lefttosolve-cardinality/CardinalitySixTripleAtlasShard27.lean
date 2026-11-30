import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard108Trace : SixTripleTrace :=
  .forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 2 20 (.split 24 (.split 7
  (.forbidScore 1 13 (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 2 24
  (.badScore 1))))) (.forceUnion 3 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13 (.badScore 2)) (.split 13
  (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))))
  (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 9 17
  (.forceScore 2 7 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 18 (.badScore 2)))))))) (.forceUnion 2 12
  (.forceUnion 9 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 1))))))))
  (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19
  (.forceScore 1 20 (.forceUnion 2 20 (.badScore 2))))))) (.forceUnion 3 18 (.forceUnion 10 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 9 17 (.split 18
  (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))) (.forceUnion 10 18 (.badScore 2))))))
  (.forceUnion 2 12 (.forceUnion 9 12 (.badScore 1)))))

theorem sixTripleShard108 : UpperAtlasSound sixTripleRawAtlas 3900736013 65906 :=
  upperAtlas_from_check _ _ _ sixTripleShard108Trace (by decide +kernel)

def sixTripleShard109Trace : SixTripleTrace :=
  .forceUnion 3 6 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 2 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2)))))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceScore 2 11
  (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24
  (.split 11 (.forbidScore 0 13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22
  (.forceScore 0 25 (.badScore 1))))) (.forbidScore 0 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))))) (.forceUnion 2 24 (.badScore 2))) (.forceUnion 2 20 (.badScore 2))) (.forceUnion 6 18
  (.badScore 2))))) (.forceUnion 2 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion
  3 18 (.forceUnion 6 18 (.badScore 0)))))) (.forceUnion 2 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 6 18 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2))))))))) (.forceUnion 3 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.split 20 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1)))))
  (.forceUnion 2 20 (.badScore 0))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forceScore 2 13
  (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 13 (.split 21
  (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))
  (.forbidScore 0 21 (.badScore 1))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.forceUnion 17 20
  (.badScore 0)))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))) (.split 17 (.split 18 (.forbidScore 0 13
  (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 10 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.forbidScore 1
  13 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1)))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18
  (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 0 20 (.badScore 1))))))))))))

theorem sixTripleShard109 : UpperAtlasSound sixTripleRawAtlas 3900735565 66354 :=
  upperAtlas_from_check _ _ _ sixTripleShard109Trace (by decide +kernel)

def sixTripleShard110Trace : SixTripleTrace :=
  .forceUnion 2 9 (.forceUnion 3 6 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 13
  (.split 14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 2 24 (.badScore 1)))
  (.forceUnion 2 20 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 3 18
  (.forceUnion 6 18 (.split 20 (.split 24 (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forceScore 0 25
  (.badScore 1)))) (.forbidScore 0 14 (.forbidScore 0 21 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 2 24
  (.badScore 2))) (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 9 17
  (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14
  (.forceScore 1 21 (.badScore 2)))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20 (.badScore 2)))
  (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 2 12 (.forceUnion 9 12 (.split 17 (.forceScore 0 18 (.forceUnion
  3 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 6 18
  (.forbidScore 0 20 (.badScore 1)))))))))) (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.forbidScore 1 13
  (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.forbidScore 0 21 (.badScore 1)))))) (.forceUnion 3 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2))))))) (.forceUnion 2 17
  (.forceUnion 9 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 2 20 (.badScore 2)))) (.forceUnion
  6 18 (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 9 12 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 9
  17 (.badScore 1)))))))))

theorem sixTripleShard110 : UpperAtlasSound sixTripleRawAtlas 3900736077 65842 :=
  upperAtlas_from_check _ _ _ sixTripleShard110Trace (by decide +kernel)

def sixTripleShard111Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 2 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2)))))) (.forceUnion 2 20 (.badScore 0))) (.forceUnion 3 18 (.split 20 (.split 24 (.split 11
  (.forbidScore 0 13 (.badScore 2)) (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore
  0 25 (.badScore 1))))) (.forbidScore 0 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1))))))) (.forceUnion 2 24 (.badScore 2))) (.forceUnion 2 20 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14 (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 2 12
  (.forceUnion 5 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0))))))))
  (.forceUnion 3 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 13 (.split 14 (.split 19
  (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0
  22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 2 24 (.badScore 1))) (.forceUnion 2 20
  (.forceUnion 5 20 (.badScore 0)))) (.forceUnion 3 18 (.forceUnion 10 18 (.split 20 (.split 24 (.split 13
  (.forceScore 2 14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2))))
  (.forbidScore 1 13 (.badScore 2))) (.forceUnion 2 20 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2 14 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))) (.forbidScore 0 14 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 2 24 (.badScore 2)))
  (.forceUnion 2 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2)))))) (.forceUnion 2 12 (.forceUnion 5 12
  (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 10 18 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion
  5 17 (.forceScore 0 18 (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1))))))))))))

theorem sixTripleShard111 : UpperAtlasSound sixTripleRawAtlas 3900735533 66386 :=
  upperAtlas_from_check _ _ _ sixTripleShard111Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
