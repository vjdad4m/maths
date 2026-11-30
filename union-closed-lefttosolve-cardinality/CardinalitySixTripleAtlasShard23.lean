import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard92Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.badScore 2))))) (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 2))))
  (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 2)))) (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0
  25 (.forceScore 0 26 (.forbidScore 1 13 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 0 11
  (.forceScore 0 25 (.badScore 2))))))) (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.split 18
  (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 3 18 (.forceUnion 4 18
  (.forceUnion 10 18 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 2 13 (.forceScore 0 18
  (.badScore 2)))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1))) (.forceUnion 3 17 (.forceUnion 4
  17 (.forceScore 0 25 (.forceScore 0 26 (.badScore 1)))))))))) (.forceUnion 3 9 (.forceUnion 4 9 (.split 10 (.split
  12 (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 3
  18 (.forceUnion 4 18 (.forbidScore 0 14 (.badScore 2))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.badScore 2))))) (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1))) (.forceUnion 3 17 (.forceUnion 4
  17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 1))))))) (.forceUnion 4 10 (.forbidScore 1 12 (.forceScore 1 17
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1)))))))))))

theorem sixTripleShard92 : UpperAtlasSound sixTripleRawAtlas 3900735513 65894 :=
  upperAtlas_from_check _ _ _ sixTripleShard92Trace (by decide +kernel)

def sixTripleShard93Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceScore 0 11 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 6 12 (.forceScore 0 11 (.forbidScore 0 13
  (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))))) (.forceUnion 3 10 (.forceUnion 4 10
  (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 13 (.forceScore 1 18
  (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 0 25 (.forceScore 0 26 (.badScore 2))))))
  (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion
  3 17 (.forceUnion 4 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))))))) (.forceUnion
  3 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 0 26 (.badScore 2)))))) (.forceUnion 6 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.badScore 0)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.badScore 1)))
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 1)))))) (.forceScore 1 17
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1)))))))))))

theorem sixTripleShard93 : UpperAtlasSound sixTripleRawAtlas 3900735577 65830 :=
  upperAtlas_from_check _ _ _ sixTripleShard93Trace (by decide +kernel)

def sixTripleShard94Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forceScore 0 19 (.forceScore 0 25
  (.forceScore 0 26 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceScore 0 11 (.forceScore 0 25 (.badScore 2)))))) (.forceUnion 5 12 (.forceScore 0 11 (.forbidScore 0 14
  (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))))) (.forceUnion 3 10 (.forceUnion 4 10
  (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26 (.forbidScore 1 13 (.forceScore 1 18
  (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 0 25 (.forceScore 0 26 (.badScore 2))))))
  (.forceUnion 5 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0))))))))) (.forceUnion 3 9
  (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.forbidScore 1 14 (.forceScore 1 18 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 0 26 (.badScore 2)))))) (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18
  (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0 14
  (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 19 (.forceScore 0 25
  (.badScore 1))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26 (.badScore 1))))))
  (.forceScore 1 17 (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.badScore 1)))))))))))

theorem sixTripleShard94 : UpperAtlasSound sixTripleRawAtlas 3900735545 65862 :=
  upperAtlas_from_check _ _ _ sixTripleShard94Trace (by decide +kernel)

def sixTripleShard95Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 5 12 (.badScore 0)))
  (.forceUnion 3 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 3 18
  (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forbidScore 0 13 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 5 12 (.badScore 0)))))) (.forceUnion 3 9 (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 3 18 (.forceUnion 4 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0 14 (.forceScore 0 18
  (.badScore 2))))))) (.forceUnion 6 12 (.badScore 0))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 18
  (.forceUnion 3 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.badScore 0))))))))))

theorem sixTripleShard95 : UpperAtlasSound sixTripleRawAtlas 3900735609 65798 :=
  upperAtlas_from_check _ _ _ sixTripleShard95Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
