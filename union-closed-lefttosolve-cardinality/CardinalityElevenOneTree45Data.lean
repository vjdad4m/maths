import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape45 : OmissionShape := [(1,0), (2,2), (2,4)]
def elevenOneMask45 : ℕ := 24617954624821921569373398954915041021773577173688268854321003636782336983748451320717322370113193637452825598913541060040009242452507624011741568757855498345360202425877489609201790761260822960365131795803600443904392282813304766155257523658366507099333129323933811989258888934981207204653813772257046029604832243681366481515049970663046976494003305456001414440249629004829335810157952956305603487298744300096991689356223920909752208257112896081266707002880492846855104846046774476855986497690155281533735888090657360484889667771832212784220937555887471308053675157035657548433271215557597575335415044640778424942593
theorem elevenOneMask45_checked : binaryLPSlots 11 elevenOneShape45 elevenOneMask45 := by decide +kernel

def elevenOneFix45_1 : List (ℕ×Bool) := []
def elevenOneWires45_1_0 : List (ℕ×MaskRewire 11) := [
  (392,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (648,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1160,[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (776,[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1288,[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1544,[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (400,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (656,[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10])
]
def elevenOneWires45_1_1 : List (ℕ×MaskRewire 11) := [
  (1168,[0, 1, 2, 4, 3, 5, 6, 7, 9, 10, 8]),
  (784,[0, 1, 2, 4, 3, 5, 6, 9, 7, 8, 10]),
  (1296,[0, 1, 2, 4, 3, 5, 6, 9, 7, 10, 8]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8])
]
def elevenOneWires45_1Suffix0 : List (ℕ×MaskRewire 11) := elevenOneWires45_1_0 ++ elevenOneWires45_1_1
def elevenOneWires45_1 : List (ℕ×MaskRewire 11) := elevenOneWires45_1Suffix0
def elevenOneFix45_2 : List (ℕ×Bool) := [(392,false), (648,false), (1160,false), (776,false), (1288,false), (1544,false), (400,false), (656,false), (1168,false), (784,false), (1296,false), (1552,false)]
def elevenOneCombo45_2 : ShapeLPCombo 11 := [
  (22, .union 25 1537),
  (4, .union 30 145),
  (34, .union 30 385),
  (16, .union 30 1537),
  (7, .union 31 641),
  (3, .union 31 896),
  (16, .union 31 1041),
  (30, .union 137 769),
  (6, .union 145 1281),
  (21, .union 145 1792),
  (17, .union 152 521),
  (9, .union 265 286),
  (11, .union 265 897),
  (1, .union 265 1537),
  (11, .union 265 1793),
  (3, .union 273 280),
  (11, .union 273 896),
  (16, .union 273 1408),
  (15, .union 280 1664),
  (11, .union 286 1409),
  (5, .union 385 521),
  (8, .union 521 1153),
  (30, .union 529 1153),
  (17, .union 536 641),
  (14, .union 641 1281),
  (8, .union 769 1041),
  (19, .union 896 1054),
  (7, .union 1033 1041),
  (11, .union 1033 1665),
  (13, .union 1033 1792),
  (17, .union 1048 1408),
  (19, .union 1281 1664),
  (3, .score 0),
  (5, .score 3),
  (5, .score 4),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (318, .known 2047),
  (221, .known 2046),
  (25, .fixed 392 false),
  (25, .fixed 400 false),
  (25, .fixed 648 false),
  (25, .fixed 656 false),
  (25, .fixed 776 false),
  (25, .fixed 784 false),
  (25, .fixed 1160 false),
  (25, .fixed 1168 false),
  (25, .fixed 1288 false),
  (25, .fixed 1296 false),
  (25, .fixed 1544 false),
  (25, .fixed 1552 false)
]
def elevenOneFix45_3 : List (ℕ×Bool) := [(392,true)]
def elevenOneCombo45_3 : ShapeLPCombo 11 := [
  (8, .union 25 392),
  (8, .union 25 1153),
  (27, .union 30 392),
  (20, .union 31 392),
  (6, .union 137 641),
  (1, .union 137 1048),
  (4, .union 137 1153),
  (22, .union 145 392),
  (7, .union 265 273),
  (3, .union 265 392),
  (2, .union 265 521),
  (2, .union 265 1049),
  (17, .union 273 392),
  (1, .union 273 1408),
  (3, .union 280 1153),
  (11, .union 385 392),
  (10, .union 385 1048),
  (10, .union 392 400),
  (11, .union 392 521),
  (32, .union 392 529),
  (9, .union 392 657),
  (29, .union 392 769),
  (8, .union 392 776),
  (19, .union 392 784),
  (14, .union 392 896),
  (33, .union 392 1041),
  (11, .union 392 1054),
  (6, .union 392 1153),
  (6, .union 392 1160),
  (24, .union 392 1281),
  (9, .union 392 1288),
  (20, .union 392 1296),
  (5, .union 392 1408),
  (8, .union 392 1409),
  (37, .union 392 1537),
  (26, .union 392 1552),
  (22, .union 392 1553),
  (22, .union 392 1664),
  (15, .union 392 1665),
  (25, .union 392 1792),
  (20, .union 392 1793),
  (1, .union 393 785),
  (8, .union 521 1281),
  (9, .union 536 1408),
  (21, .union 641 1033),
  (1, .union 769 1033),
  (10, .union 785 1169),
  (1, .union 785 1665),
  (7, .union 897 1153),
  (1, .score 0),
  (4, .score 3),
  (3, .score 4),
  (3, .score 7),
  (3, .score 8),
  (2, .score 9),
  (2, .score 10),
  (195, .known 2047),
  (155, .known 2046),
  (527, .fixed 392 true)
]

end UnionClosedBoundary.FiniteMask
