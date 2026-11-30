import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard188Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard188 : UpperAtlasSound sixTripleRawAtlas 3900735751 65560 :=
  upperAtlas_from_check _ _ _ sixTripleShard188Trace (by decide +kernel)

def sixTripleShard189Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 2 8 (.forceUnion 1 10 (.split 6 (.split 12 (.split 17 (.split 18 (.forceScore 1 7
  (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20
  (.forceUnion 8 20 (.badScore 1))))))))) (.forceUnion 1 18 (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13
  (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 1 20 (.badScore 2))))))))) (.forceUnion 2 17 (.forceUnion 8 17
  (.split 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 1 20 (.badScore
  2)))))) (.forceUnion 8 18 (.forceScore 1 7 (.forbidScore 1 13 (.forbidScore 1 14 (.badScore 2)))))))))
  (.forceUnion 1 12 (.forceUnion 2 12 (.forceScore 1 7 (.forceScore 1 17 (.forceUnion 2 17 (.forceUnion 8 17
  (.badScore 1)))))))) (.forceUnion 1 6 (.forceUnion 6 8 (.split 12 (.split 17 (.split 18 (.forbidScore 1 13
  (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 1)))))))
  (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.forceUnion 1 20
  (.forceUnion 8 20 (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 8 17 (.split 18 (.forbidScore 1 13
  (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 1)))))) (.forceUnion 6 18
  (.forceUnion 8 18 (.forbidScore 1 13 (.forceScore 1 20 (.badScore 2))))))))) (.forceUnion 1 12 (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 1 22 (.split 17 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1))) (.forceUnion 8
  17 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))))))))))))))

theorem sixTripleShard189 : UpperAtlasSound sixTripleRawAtlas 3900735759 65584 :=
  upperAtlas_from_check _ _ _ sixTripleShard189Trace (by decide +kernel)

def sixTripleShard190Trace : SixTripleTrace :=
  .forceUnion 1 8 (.forceUnion 2 5 (.forceUnion 2 8 (.forceUnion 1 10 (.forceUnion 5 8 (.split 6 (.split 12 (.split
  17 (.split 18 (.forbidScore 1 14 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20
  (.forceUnion 8 20 (.badScore 1))))))) (.forceUnion 1 18 (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20
  (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 1))))))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.split 18 (.forbidScore 1 14 (.forceScore 1 20 (.forceUnion 2 20 (.forceUnion 8 20 (.badScore
  1))))) (.forceUnion 8 18 (.forbidScore 1 14 (.forceScore 1 20 (.badScore 2))))))))) (.forceUnion 2 12 (.forceScore
  1 19 (.forceScore 1 21 (.forceScore 1 22 (.split 17 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))
  (.forceUnion 8 17 (.forceScore 1 18 (.forceUnion 8 18 (.badScore 1)))))))))) (.forceUnion 6 8 (.split 12 (.split
  17 (.split 18 (.forceScore 1 19 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 2 20 (.badScore 0)))))
  (.forceUnion 1 18 (.forceUnion 6 18 (.forceUnion 8 18 (.forceScore 1 20 (.forceUnion 1 20 (.forceUnion 8 20
  (.badScore 0)))))))) (.forceUnion 2 17 (.forceUnion 5 17 (.forceUnion 8 17 (.split 18 (.forceScore 1 20
  (.forceUnion 2 20 (.forceUnion 8 20 (.badScore 0)))) (.forceUnion 6 18 (.forceUnion 8 18 (.forceScore 1 20
  (.forceUnion 8 20 (.badScore 1)))))))))) (.split 17 (.forceScore 1 19 (.forceScore 1 21 (.forceScore 1 22
  (.forceScore 0 18 (.forceUnion 8 18 (.forbidScore 0 20 (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 5 17
  (.forceUnion 8 17 (.forceScore 1 22 (.split 18 (.forbidScore 0 20 (.badScore 1)) (.forceUnion 8 18 (.forceScore 1
  20 (.forceUnion 8 20 (.badScore 0)))))))))))))))))

theorem sixTripleShard190 : UpperAtlasSound sixTripleRawAtlas 3900735791 65552 :=
  upperAtlas_from_check _ _ _ sixTripleShard190Trace (by decide +kernel)

def sixTripleShard191Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 8 (.forceUnion 1 16 (.forceUnion 2 8 (.forceUnion 1 10 (.forceUnion 2 16
  (.forceUnion 1 18 (.forceUnion 8 16 (.forceUnion 1 24 (.forceUnion 2 24 (.split 5 (.split 6 (.forceScore 1 7
  (.forbidScore 1 13 (.badScore 2))) (.forceUnion 1 6 (.forceUnion 6 8 (.forceUnion 6 16 (.forbidScore 1 13
  (.badScore 2)))))) (.forceUnion 2 5 (.forceUnion 5 8 (.forceUnion 5 16 (.split 6 (.forbidScore 1 14 (.badScore 2))
  (.forceUnion 6 8 (.forceUnion 6 16 (.forceScore 1 20 (.forceUnion 8 20 (.badScore 1)))))))))))))))))))

theorem sixTripleShard191 : UpperAtlasSound sixTripleRawAtlas 3900801287 16 :=
  upperAtlas_from_check _ _ _ sixTripleShard191Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
