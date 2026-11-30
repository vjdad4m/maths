import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard56Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.forbidScore 1 11 (.badScore 2))))) (.forceUnion 1 20 (.badScore
  0))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14 (.badScore
  2))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.split
  13 (.forceScore 2 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forbidScore 0 14
  (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))) (.forceUnion 1 24 (.badScore 2)))
  (.forceUnion 1 20 (.badScore 2))) (.forceUnion 6 18 (.badScore 2))))) (.forceUnion 1 12 (.forceUnion 2 12
  (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))
  (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forbidScore 1 13 (.forceScore 1
  19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 1 20 (.badScore 0))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.forceScore 2 13 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17
  (.split 18 (.split 20 (.split 24 (.split 13 (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 21 (.badScore 1))) (.forceUnion 1 24
  (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 2)))))) (.forceUnion 1 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore
  0)))) (.forceUnion 2 17 (.split 18 (.forbidScore 0 21 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18
  (.forbidScore 0 21 (.badScore 1))))))))))))

theorem sixTripleShard56 : UpperAtlasSound sixTripleRawAtlas 3900735566 66353 :=
  upperAtlas_from_check _ _ _ sixTripleShard56Trace (by decide +kernel)

def sixTripleShard57Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 13
  (.split 14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore
  1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 1 18 (.forceUnion 6 18 (.split 20 (.split 24
  (.split 13 (.forceScore 2 14 (.forbidScore 0 21 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 14
  (.forbidScore 0 21 (.forceScore 0 25 (.badScore 1))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20
  (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 9 17 (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2
  14 (.forceScore 1 21 (.badScore 2))) (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))) (.forceUnion 2 24
  (.badScore 1))) (.forceUnion 1 20 (.badScore 2))) (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 1 12
  (.forceUnion 2 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 2
  17 (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 6 18 (.forbidScore 0 21 (.badScore 1)))))))))) (.forceUnion 6
  10 (.split 12 (.split 17 (.split 18 (.forbidScore 1 13 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20
  (.forceUnion 2 20 (.badScore 0)))))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 1 13
  (.forceScore 1 20 (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 9 17 (.split 18 (.forbidScore 1 13
  (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2)))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2)))))))
  (.forceUnion 1 12 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 10 18 (.badScore 1)))))))))))))

theorem sixTripleShard57 : UpperAtlasSound sixTripleRawAtlas 3900736078 65841 :=
  upperAtlas_from_check _ _ _ sixTripleShard57Trace (by decide +kernel)

def sixTripleShard58Trace : SixTripleTrace :=
  .forceUnion 2 5 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore
  1)))))))) (.forceUnion 1 24 (.forceUnion 2 24 (.forbidScore 1 11 (.badScore 2))))) (.forceUnion 1 20 (.badScore
  0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 11 (.forbidScore 0 13 (.badScore 2)) (.split 13 (.forceScore
  2 14 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forbidScore 0 14 (.forbidScore 0
  21 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 1 20
  (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.badScore 0)))))))) (.forceUnion 1 10 (.split 12 (.split 17 (.split 18
  (.split 20 (.split 24 (.split 13 (.split 14 (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1
  22 (.forceScore 0 25 (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1)))) (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))) (.forceUnion 1 18
  (.forceUnion 10 18 (.split 20 (.split 24 (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2)))
  (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20
  (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17 (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2
  14 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 14 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))) (.forceUnion 1 24 (.badScore 2))) (.forceUnion 2 20 (.badScore 2))) (.forceUnion 10 18
  (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 2 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion
  10 18 (.badScore 1)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceScore 0 18 (.forceUnion 10 18 (.forbidScore 0 22
  (.badScore 1))))))))))))

theorem sixTripleShard58 : UpperAtlasSound sixTripleRawAtlas 3900735534 66385 :=
  upperAtlas_from_check _ _ _ sixTripleShard58Trace (by decide +kernel)

def sixTripleShard59Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 1 20
  (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 14 (.split 21 (.forceScore 1 22 (.forceScore 0 25
  (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 21 (.badScore 1)))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 0 20 (.badScore 1))))))))
  (.forceUnion 2 12 (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion
  2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forbidScore 0 22 (.badScore 1))))))))) (.split 12
  (.split 17 (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20
  (.badScore 0)))))) (.forceUnion 1 18 (.forceUnion 10 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 1 20
  (.badScore 2))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 1 14
  (.forceScore 1 20 (.badScore 2))) (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.forceScore 0 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 10 18
  (.badScore 1)))))))))))))

theorem sixTripleShard59 : UpperAtlasSound sixTripleRawAtlas 3900736046 65873 :=
  upperAtlas_from_check _ _ _ sixTripleShard59Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
