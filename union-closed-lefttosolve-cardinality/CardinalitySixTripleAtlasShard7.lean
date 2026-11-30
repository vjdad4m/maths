import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard28Trace : SixTripleTrace :=
  .forceUnion 2 5 (.forceUnion 2 8 (.forceUnion 3 8 (.forceUnion 5 8 (.split 6 (.split 9 (.split 12 (.split 17
  (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 2 20 (.badScore 0))))) (.forceUnion
  3 18 (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forceScore 2 14 (.forceScore 1 18 (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 1 17
  (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1))))))) (.split 12 (.split 17 (.forbidScore 1 14
  (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2))))))) (.forceUnion 2 12 (.badScore 1))))
  (.forceUnion 6 8 (.split 9 (.split 12 (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18 (.badScore
  0)))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 6 18 (.badScore
  0))))))) (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.split 12 (.split 17
  (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 2 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))))))
  (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1))))))))))))

theorem sixTripleShard28 : UpperAtlasSound sixTripleRawAtlas 3900735788 65555 :=
  upperAtlas_from_check _ _ _ sixTripleShard28Trace (by decide +kernel)

def sixTripleShard29Trace : SixTripleTrace :=
  .forceUnion 2 8 (.forceUnion 2 16 (.forceUnion 8 16 (.forceUnion 2 24 (.split 3 (.split 5 (.split 6 (.split 9
  (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2)))) (.forceUnion 2 9 (.badScore 1)))
  (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 12 (.badScore
  2)))) (.forceUnion 2 9 (.badScore 1)))))) (.forceUnion 2 5 (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.split 9
  (.forceScore 2 11 (.forbidScore 1 12 (.badScore 2))) (.forceUnion 2 9 (.badScore 1))) (.forceUnion 6 8
  (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 2 9 (.badScore 1)))))))))) (.forceUnion 3 8 (.forceUnion 3 16
  (.split 5 (.split 6 (.split 9 (.forceScore 2 7 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 1)))) (.forceUnion 9
  16 (.badScore 1))) (.forceUnion 3 6 (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forceScore 2 12 (.forceUnion 12
  16 (.badScore 1))) (.forceUnion 9 16 (.badScore 1))))))) (.forceUnion 2 5 (.forceUnion 5 8 (.forceUnion 5 16
  (.split 6 (.split 9 (.forceScore 2 12 (.forceUnion 2 12 (.badScore 1))) (.forceUnion 9 16 (.badScore 1)))
  (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.forbidScore 0 12 (.badScore 2)) (.forceUnion 9 16 (.badScore
  1))))))))))))))))

theorem sixTripleShard29 : UpperAtlasSound sixTripleRawAtlas 3900801284 19 :=
  upperAtlas_from_check _ _ _ sixTripleShard29Trace (by decide +kernel)

def sixTripleShard30Trace : SixTripleTrace :=
  .forceUnion 2 4 (.split 5 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0
  11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 4 18 (.forbidScore 0 7 (.badScore 2))))
  (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 2)))) (.forceUnion 2 12 (.forbidScore 0 7 (.forceScore 0 11
  (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 2 17 (.badScore 2)))))))) (.forceUnion 4 10 (.split 12 (.split
  17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 7 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2))))))) (.split 17 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion
  2 17 (.forceUnion 4 17 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))))))) (.forceUnion
  2 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4
  18 (.forbidScore 0 7 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.badScore 2))))) (.forceUnion 2 12 (.forbidScore 0 7 (.badScore 1)))) (.forceUnion 4 10 (.forceScore 1 7
  (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1))))))))))) (.forceUnion 2 5
  (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 17
  (.forceUnion 2 17 (.badScore 2))))))) (.forceUnion 4 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13
  (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 2 9 (.forceUnion 4 9
  (.split 10 (.forbidScore 0 12 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore
  0)))))) (.forceUnion 4 10 (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore
  0))))))))))))

theorem sixTripleShard30 : UpperAtlasSound sixTripleRawAtlas 3900735508 65803 :=
  upperAtlas_from_check _ _ _ sixTripleShard30Trace (by decide +kernel)

def sixTripleShard31Trace : SixTripleTrace :=
  .forceUnion 2 4 (.forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22
  (.forceScore 0 24 (.badScore 1))))))))) (.forceUnion 3 18 (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13
  (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14
  (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 2 17
  (.forceUnion 4 17 (.badScore 0)))))))) (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 3 18
  (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 4 17
  (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1)))))
  (.forceUnion 4 18 (.badScore 2)))))) (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18
  (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forbidScore 0 13 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))))))) (.forceUnion 2 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17
  (.split 18 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1)))))
  (.forceUnion 3 18 (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24
  (.badScore 1)))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 2 14 (.forceScore 0 18
  (.badScore 2))))))) (.forceUnion 2 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 0))))))
  (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 4 18 (.forceUnion 10 18
  (.badScore 1))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 4 18
  (.badScore 2))))))) (.forceScore 1 19 (.forceScore 1 21 (.forceScore 0 17 (.forceUnion 9 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))))))))))

theorem sixTripleShard31 : UpperAtlasSound sixTripleRawAtlas 3900735516 65827 :=
  upperAtlas_from_check _ _ _ sixTripleShard31Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
