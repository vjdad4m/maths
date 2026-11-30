import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard100Trace : SixTripleTrace :=
  .forceUnion 4 8 (.forceUnion 4 16 (.forceUnion 8 16 (.forceUnion 4 24 (.split 3 (.split 5 (.split 6 (.split 9
  (.forceScore 2 7 (.forceScore 2 10 (.forceUnion 4 10 (.forceUnion 10 16 (.badScore 1))))) (.forceUnion 4 9
  (.forceUnion 9 16 (.badScore 1)))) (.forceUnion 6 8 (.forceUnion 6 16 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1))))))) (.forceUnion 5 8 (.forceUnion 5 16 (.forceScore 0 11 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))))) (.forceUnion 3 4 (.forceUnion 3 8 (.forceUnion 3 16
  (.split 5 (.split 6 (.split 9 (.forceScore 2 10 (.forceUnion 4 10 (.forceUnion 10 16 (.badScore 1)))) (.forceUnion
  4 9 (.forceUnion 9 16 (.badScore 1)))) (.forceUnion 6 8 (.forceUnion 6 16 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1)))))) (.forceUnion 5 8 (.forceUnion 5 16 (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 6
  (.forceUnion 6 8 (.badScore 0)))))))))))))))

theorem sixTripleShard100 : UpperAtlasSound sixTripleRawAtlas 3900801297 6 :=
  upperAtlas_from_check _ _ _ sixTripleShard100Trace (by decide +kernel)

def sixTripleShard101Trace : SixTripleTrace :=
  .split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 11 (.badScore
  2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 2 24 (.badScore 1)))
  (.forceUnion 2 20 (.badScore 2))) (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 19 (.badScore 2))))))) (.forceUnion 2 17 (.badScore 2))) (.forceUnion 2 12 (.split 17 (.split 18
  (.forbidScore 0 7 (.badScore 1)) (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 2 20
  (.badScore 0)))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 0 18
  (.badScore 2))))))))) (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 11
  (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2))))) (.forceUnion 2 20 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 2 11 (.forbidScore 1 13
  (.badScore 2)))))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 1 18 (.badScore 2)))))))) (.forceUnion 2 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 11
  (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 10 18 (.badScore 1)))))) (.forceUnion 2 17 (.split 18
  (.forceScore 1 7 (.forbidScore 1 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 10 18 (.badScore 2))))))))
  (.forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1
  14 (.forceScore 1 19 (.badScore 2))))) (.split 20 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14
  (.badScore 2)))) (.forceUnion 2 20 (.badScore 2)))) (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 2))))
  (.forceUnion 2 12 (.forceUnion 9 12 (.badScore 1)))) (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 18 (.forceUnion 10 18 (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 9 17
  (.forceScore 1 7 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 2 12 (.badScore 1)))))

theorem sixTripleShard101 : UpperAtlasSound sixTripleRawAtlas 3900735493 65914 :=
  upperAtlas_from_check _ _ _ sixTripleShard101Trace (by decide +kernel)

def sixTripleShard102Trace : SixTripleTrace :=
  .split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore
  0 13 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 2 24 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))))
  (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 13
  (.badScore 2)))))) (.forceUnion 2 17 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 13 (.forceScore 2 14
  (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 2 12 (.split 17 (.forbidScore 0 7 (.forceScore 0 11
  (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0)))))) (.forceUnion 2 17 (.split 18
  (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))) (.forceUnion 6 18 (.badScore 2)))))))
  (.forceUnion 6 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1)))
  (.forceUnion 2 20 (.badScore 0))) (.forceUnion 6 18 (.forceUnion 10 18 (.forceScore 2 7 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2))))))) (.forceUnion 2 17 (.split 18 (.split 20 (.split 24 (.split 7 (.forbidScore
  1 11 (.badScore 2)) (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 2 24
  (.badScore 1))) (.forceUnion 2 20 (.badScore 2))) (.forceUnion 6 18 (.badScore 2))))) (.split 17 (.split 18
  (.forbidScore 0 7 (.badScore 1)) (.forceUnion 6 18 (.forceUnion 10 18 (.forbidScore 0 7 (.badScore 1)))))
  (.forceUnion 2 17 (.split 18 (.split 20 (.forceScore 1 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 2 20
  (.badScore 0))) (.forceUnion 6 18 (.forceUnion 10 18 (.badScore 2))))))))

theorem sixTripleShard102 : UpperAtlasSound sixTripleRawAtlas 3900735557 66362 :=
  upperAtlas_from_check _ _ _ sixTripleShard102Trace (by decide +kernel)

def sixTripleShard103Trace : SixTripleTrace :=
  .forceUnion 2 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2)))))) (.forceUnion 2 20 (.forbidScore 0 7
  (.forbidScore 0 13 (.badScore 2))))) (.forceUnion 6 18 (.split 20 (.split 24 (.split 7 (.forbidScore 1 13
  (.badScore 2)) (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2)))) (.forceUnion 2 24 (.badScore 1)))
  (.forceScore 2 7 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 2 17 (.forceUnion 9 17 (.forceScore 2 7
  (.forceScore 2 13 (.forceScore 2 14 (.forceScore 1 18 (.badScore 2)))))))) (.forceUnion 2 12 (.forceUnion 9 12
  (.forceScore 1 7 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 9 17 (.badScore 1)))))))) (.forceUnion 6 10
  (.split 12 (.split 17 (.forceScore 1 7 (.forbidScore 1 13 (.forceScore 1 18 (.forceUnion 6 18 (.forceUnion 10 18
  (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 9 17 (.forceScore 1 7 (.forbidScore 1 13 (.forceScore 1 18
  (.badScore 2))))))) (.forceUnion 9 12 (.badScore 1)))))

theorem sixTripleShard103 : UpperAtlasSound sixTripleRawAtlas 3900736069 65850 :=
  upperAtlas_from_check _ _ _ sixTripleShard103Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
