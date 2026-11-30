import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard140Trace : SixTripleTrace :=
  .forceUnion 1 10 (.forceUnion 3 5 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 13 (.split 14
  (.split 19 (.forbidScore 0 21 (.badScore 1)) (.split 21 (.forceScore 1 22 (.forceScore 0 25 (.badScore 1)))
  (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1))))) (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 24 (.badScore 1)))
  (.forceUnion 1 20 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 1 18
  (.forceUnion 10 18 (.split 20 (.split 24 (.split 13 (.forceScore 2 14 (.forceScore 1 21 (.badScore 2)))
  (.forbidScore 1 14 (.forceScore 1 21 (.badScore 2)))) (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20
  (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 5 17 (.split 18 (.split 20 (.split 24 (.split 13 (.forceScore 2
  14 (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 14 (.forbidScore 0 22 (.forceScore 0 25
  (.badScore 1))))) (.forceUnion 1 24 (.badScore 2))) (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))
  (.forceUnion 10 18 (.badScore 2)))))) (.forceUnion 1 12 (.forceUnion 10 12 (.split 17 (.forceScore 0 18
  (.forceUnion 1 18 (.forceUnion 10 18 (.badScore 1)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceScore 0 18
  (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1)))))))))))

theorem sixTripleShard140 : UpperAtlasSound sixTripleRawAtlas 3900736555 66388 :=
  upperAtlas_from_check _ _ _ sixTripleShard140Trace (by decide +kernel)

def sixTripleShard141Trace : SixTripleTrace :=
  .forceUnion 3 5 (.forceUnion 3 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 1 20
  (.badScore 0))) (.forceUnion 1 18 (.split 20 (.split 24 (.split 14 (.split 21 (.forceScore 1 22 (.forceScore 0 25
  (.badScore 1))) (.forbidScore 0 22 (.forceScore 0 25 (.badScore 1)))) (.forbidScore 0 21 (.badScore 1)))
  (.forceUnion 1 24 (.badScore 1))) (.forceUnion 1 20 (.forceUnion 18 20 (.badScore 0)))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 2 14 (.forbidScore 2 18 (.forbidScore 0 20 (.badScore 1))))))))
  (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1)))) (.forceUnion 1 18
  (.split 20 (.forbidScore 1 14 (.forceScore 1 21 (.forbidScore 0 22 (.badScore 1)))) (.forceUnion 1 20 (.badScore
  0))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14 (.forbidScore 0 20
  (.badScore 1))) (.forceScore 2 14 (.forbidScore 0 20 (.badScore 1))))))))) (.split 12 (.split 17 (.split 18
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forbidScore 0 22 (.badScore 1))))))
  (.forceUnion 1 18 (.forceUnion 10 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2)))))))
  (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 1 14 (.forceScore 1 20 (.badScore
  2))) (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 10 12 (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 5
  17 (.forceUnion 9 17 (.badScore 1))))))))))

theorem sixTripleShard141 : UpperAtlasSound sixTripleRawAtlas 3900736043 65876 :=
  upperAtlas_from_check _ _ _ sixTripleShard141Trace (by decide +kernel)

def sixTripleShard142Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24
  (.forceUnion 1 24 (.badScore 1)))))))))) (.forceUnion 1 18 (.forceUnion 6 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 5 17 (.split 18 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 6 18 (.badScore 2)))))) (.forceUnion 1 12
  (.forceUnion 6 12 (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 6 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1))))))
  (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21
  (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 3 17 (.forceUnion 5 17 (.split 18 (.forbidScore 0 13
  (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24 (.badScore 1)))))) (.forceUnion 6 18
  (.forceUnion 10 18 (.badScore 2))))))) (.forceUnion 1 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17
  (.badScore 0))))))))) (.forceUnion 3 9 (.forceUnion 5 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore
  0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.badScore 1)))))) (.forceUnion 1
  18 (.forceUnion 6 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1))))))))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14
  (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 6 18 (.badScore 2)))))))
  (.forceUnion 6 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0)))))) (.forceUnion 6 10
  (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 20 (.badScore 1))) (.forceUnion 1 18
  (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 20 (.badScore 1)))))) (.forceUnion 3 17 (.forceUnion 5 17
  (.forceUnion 9 17 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore
  2)))))))) (.split 17 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))))))))))

theorem sixTripleShard142 : UpperAtlasSound sixTripleRawAtlas 3900735595 65812 :=
  upperAtlas_from_check _ _ _ sixTripleShard142Trace (by decide +kernel)

def sixTripleShard143Trace : SixTripleTrace :=
  .forceUnion 1 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 2)))))) (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7
  (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12 (.badScore 1)))))))) (.forceUnion 9 16 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 1))))))
  (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 1 7 (.forbidScore 1 12 (.badScore 2)))))))) (.forceUnion 1 6
  (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 6 12
  (.badScore 0))))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forceScore 2 12 (.forceUnion 1 12
  (.forceUnion 12 16 (.badScore 0)))))))) (.forceUnion 9 16 (.split 10 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 1 12 (.forceUnion 6 12 (.forceUnion 12 16 (.badScore 0)))))) (.forceUnion 1 10 (.forceUnion 6 10
  (.forceUnion 10 16 (.forbidScore 1 12 (.badScore 2))))))))))) (.forceUnion 5 16 (.split 6 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 12 16 (.badScore 0))))))
  (.forceUnion 1 10 (.forceUnion 10 16 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 1 12 (.forceUnion 10 12
  (.forceUnion 12 16 (.badScore 0))))))))) (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 2 7
  (.forceScore 2 11 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 1 10 (.forceUnion 10 16
  (.forceScore 1 7 (.forbidScore 1 12 (.badScore 2))))))))) (.forceUnion 1 6 (.forceUnion 6 16 (.split 9 (.split 10
  (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16
  (.forbidScore 0 12 (.badScore 2)))))) (.forceUnion 5 9 (.forceUnion 9 16 (.split 10 (.forceScore 0 11
  (.forbidScore 0 12 (.badScore 2))) (.forceUnion 1 10 (.forceUnion 6 10 (.forceUnion 10 16 (.forbidScore 0 12
  (.badScore 2))))))))))))))

theorem sixTripleShard143 : UpperAtlasSound sixTripleRawAtlas 3900801027 284 :=
  upperAtlas_from_check _ _ _ sixTripleShard143Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
