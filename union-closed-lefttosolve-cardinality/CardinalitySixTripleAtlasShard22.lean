import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard88Trace : SixTripleTrace :=
  .forceUnion 3 5 (.forceUnion 3 8 (.forceUnion 5 8 (.forceUnion 6 8 (.split 9 (.split 10 (.forbidScore 0 12
  (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0))))) (.split 12 (.split 17 (.forceScore 0 18
  (.forceUnion 3 18 (.forceUnion 6 18 (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17
  (.forceScore 0 18 (.forceUnion 6 18 (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17
  (.badScore 0)))))) (.split 10 (.split 12 (.split 17 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 6 18
  (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 0 18 (.forceUnion 6 18
  (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 5 17 (.badScore 0))))) (.split 12 (.split 17
  (.forceScore 1 18 (.forceUnion 3 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))) (.forceUnion 3 17
  (.forceUnion 5 17 (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.badScore 1))))))))
  (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 5 17 (.forceUnion 8 17 (.badScore 1)))))))))))

theorem sixTripleShard88 : UpperAtlasSound sixTripleRawAtlas 3900735849 65558 :=
  upperAtlas_from_check _ _ _ sixTripleShard88Trace (by decide +kernel)

def sixTripleShard89Trace : SixTripleTrace :=
  .forceUnion 8 16 (.split 3 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))))) (.forceUnion 10 16 (.forceScore 1 7 (.forceScore 1 19
  (.badScore 2))))) (.forceUnion 9 16 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))))
  (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 0))))) (.forceUnion 10 16 (.forceScore 1 7 (.forceScore 1 19 (.badScore 2)))))
  (.forceUnion 9 16 (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 21 (.badScore 2))))))))) (.forceUnion 5 8
  (.forceUnion 5 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 11 (.forceScore 2 12 (.forceUnion
  12 16 (.badScore 0))))) (.forceUnion 10 16 (.forceScore 1 7 (.forceScore 1 19 (.badScore 2))))) (.forceUnion 9 16
  (.forceScore 1 7 (.forceScore 1 19 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 5 6 (.forceUnion 6 8
  (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 9 16 (.forceScore 0 10 (.forceUnion 9 10 (.badScore 1))))))))))))
  (.forceUnion 3 8 (.forceUnion 3 16 (.split 5 (.split 6 (.split 9 (.split 10 (.forceScore 2 7 (.forceScore 2 12
  (.forceUnion 12 16 (.badScore 2)))) (.forceUnion 10 16 (.forceScore 1 7 (.forceScore 1 21 (.badScore 2)))))
  (.forceUnion 9 16 (.forceScore 1 7 (.forceScore 1 21 (.forceScore 1 22 (.badScore 2)))))) (.forceUnion 3 6
  (.forceUnion 6 8 (.forceUnion 6 16 (.split 9 (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2)))
  (.forceUnion 10 16 (.forceScore 1 21 (.badScore 2)))) (.forceUnion 9 16 (.forceScore 1 21 (.forceScore 2 10
  (.forceUnion 10 16 (.badScore 1)))))))))) (.forceUnion 3 5 (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.split 9
  (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 2))) (.forceUnion 10 16 (.forceScore 1 22 (.badScore
  2)))) (.forceUnion 9 16 (.forceScore 1 22 (.forceScore 2 10 (.forceUnion 10 16 (.badScore 1)))))) (.forceUnion 6 8
  (.forceUnion 6 16 (.split 9 (.forceScore 0 10 (.forceUnion 10 16 (.forbidScore 0 12 (.badScore 2)))) (.forceUnion
  9 16 (.split 10 (.forbidScore 0 12 (.badScore 2)) (.forceUnion 10 16 (.badScore 1)))))))))))))))

theorem sixTripleShard89 : UpperAtlasSound sixTripleRawAtlas 3900801281 22 :=
  upperAtlas_from_check _ _ _ sixTripleShard89Trace (by decide +kernel)

def sixTripleShard90Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0
  13 (.badScore 2)))) (.forceUnion 4 18 (.badScore 2))) (.forceUnion 4 17 (.badScore 2))) (.split 17 (.forceScore 0
  11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.forceUnion 4 17 (.forceScore 0 11
  (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 7
  (.badScore 1)) (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 2)))) (.forceUnion 4 17 (.forceScore 2 7
  (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2)))))) (.split 17 (.forceScore 0 11 (.badScore 1)) (.forceUnion 4
  17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1))))))))) (.forceUnion 4 9 (.split 10 (.split
  12 (.split 17 (.split 18 (.forbidScore 0 7 (.badScore 1)) (.forceUnion 4 18 (.forbidScore 0 7 (.badScore 2))))
  (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 2)))) (.split 17 (.forceScore 0 11 (.badScore 1)) (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 0 11 (.badScore 1)))))) (.forceUnion 4 10 (.forceUnion 9 10 (.badScore 1))))))
  (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 2))))) (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 6 12
  (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0))))))))
  (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1))))) (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.badScore 2))))))
  (.split 17 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 4 17 (.forbidScore 0 7 (.forceScore 0
  11 (.forbidScore 0 13 (.forceScore 0 18 (.badScore 2)))))))))) (.forceUnion 4 9 (.split 10 (.split 12 (.split 17
  (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1))))) (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2)))))) (.forceUnion 6 12 (.forbidScore 0 7
  (.forceScore 0 11 (.badScore 1))))) (.forceUnion 4 10 (.forceUnion 9 10 (.forceScore 1 7 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1)))))))))

theorem sixTripleShard90 : UpperAtlasSound sixTripleRawAtlas 3900735505 65838 :=
  upperAtlas_from_check _ _ _ sixTripleShard90Trace (by decide +kernel)

def sixTripleShard91Trace : SixTripleTrace :=
  .split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 2))))) (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2)))))
  (.forceUnion 5 12 (.forbidScore 0 7 (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0)))))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.badScore 1))))) (.forceUnion 4 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.badScore 2)))))) (.forceUnion 5 12 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))))))) (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.badScore 1))))) (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 11 (.forceScore 0 19 (.badScore 2))))))
  (.split 17 (.forbidScore 0 7 (.forceScore 0 11 (.badScore 1))) (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0
  7 (.forceScore 0 11 (.badScore 1))))))) (.forceUnion 4 10 (.forceUnion 9 10 (.forceScore 1 7 (.forceScore 0 19
  (.forceScore 0 25 (.badScore 1))))))))) (.forceUnion 5 6 (.split 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12
  (.forbidScore 0 13 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0))))))) (.forceUnion 4 10
  (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 13 (.forceScore 0 17 (.forceUnion 4 17 (.badScore 0))))))))
  (.forceUnion 4 9 (.split 10 (.forceScore 0 11 (.forbidScore 0 12 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion
  4 17 (.badScore 0)))))) (.forceUnion 4 10 (.forceUnion 9 10 (.forbidScore 0 12 (.forceScore 0 17 (.forceUnion 4 17
  (.badScore 0))))))))))

theorem sixTripleShard91 : UpperAtlasSound sixTripleRawAtlas 3900735537 65806 :=
  upperAtlas_from_check _ _ _ sixTripleShard91Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
