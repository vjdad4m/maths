import CardinalityElevenReplayNoTriplesData
import CardinalityElevenStrongTile

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplayNoTriplesLeaf2Rows0 : StrongLPCombo 11 := [
  (9, .base (.score 0)), (9, .base (.score 1)), (9, .base (.score 2)), (9, .base (.score 3)), (9, .base (.score 4)),
  (8, .base (.score 5)), (9, .base (.score 6)), (9, .base (.score 7)), (9, .base (.score 8)), (9, .base (.score 9)),
  (9, .base (.score 10)), (206, .base (.fixed 7 false)), (206, .base (.fixed 11 false)), (206, .base (.fixed 13 false)), (206, .base (.fixed 14 false)),
  (168, .base (.fixed 15 false)), (206, .base (.fixed 19 false)), (206, .base (.fixed 21 false)), (206, .base (.fixed 22 false)), (168, .base (.fixed 23 false)),
  (206, .base (.fixed 25 false)), (206, .base (.fixed 26 false)), (168, .base (.fixed 27 false)), (206, .base (.fixed 28 false)), (168, .base (.fixed 29 false)),
  (168, .base (.fixed 30 false)), (92, .base (.fixed 31 false)), (217, .base (.fixed 35 false)), (217, .base (.fixed 37 false)), (217, .base (.fixed 38 false)),
  (182, .base (.fixed 39 false)), (217, .base (.fixed 41 false)), (217, .base (.fixed 42 false)), (182, .base (.fixed 43 false)), (217, .base (.fixed 44 false)),
  (182, .base (.fixed 45 false)), (182, .base (.fixed 46 false)), (109, .base (.fixed 47 false)), (217, .base (.fixed 49 false)), (217, .base (.fixed 50 false)),
  (182, .base (.fixed 51 false)), (217, .base (.fixed 52 false)), (182, .base (.fixed 53 false)), (182, .base (.fixed 54 false)), (109, .base (.fixed 55 false)),
  (217, .base (.fixed 56 false)), (182, .base (.fixed 57 false)), (182, .base (.fixed 58 false)), (109, .base (.fixed 59 false)), (182, .base (.fixed 60 false)),
  (109, .base (.fixed 61 false)), (109, .base (.fixed 62 false)), (206, .base (.fixed 67 false)), (206, .base (.fixed 69 false)), (206, .base (.fixed 70 false)),
  (168, .base (.fixed 71 false)), (206, .base (.fixed 73 false)), (206, .base (.fixed 74 false)), (168, .base (.fixed 75 false)), (206, .base (.fixed 76 false)),
  (168, .base (.fixed 77 false)), (168, .base (.fixed 78 false)), (92, .base (.fixed 79 false)), (206, .base (.fixed 81 false)), (206, .base (.fixed 82 false)),
  (168, .base (.fixed 83 false)), (206, .base (.fixed 84 false)), (168, .base (.fixed 85 false)), (168, .base (.fixed 86 false)), (92, .base (.fixed 87 false)),
  (206, .base (.fixed 88 false)), (168, .base (.fixed 89 false)), (168, .base (.fixed 90 false)), (92, .base (.fixed 91 false)), (168, .base (.fixed 92 false)),
  (92, .base (.fixed 93 false)), (92, .base (.fixed 94 false)), (217, .base (.fixed 97 false)), (217, .base (.fixed 98 false)), (182, .base (.fixed 99 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows1 : StrongLPCombo 11 := [
  (217, .base (.fixed 100 false)), (182, .base (.fixed 101 false)), (182, .base (.fixed 102 false)), (109, .base (.fixed 103 false)), (217, .base (.fixed 104 false)),
  (182, .base (.fixed 105 false)), (182, .base (.fixed 106 false)), (109, .base (.fixed 107 false)), (182, .base (.fixed 108 false)), (109, .base (.fixed 109 false)),
  (109, .base (.fixed 110 false)), (217, .base (.fixed 112 false)), (182, .base (.fixed 113 false)), (182, .base (.fixed 114 false)), (109, .base (.fixed 115 false)),
  (182, .base (.fixed 116 false)), (109, .base (.fixed 117 false)), (109, .base (.fixed 118 false)), (182, .base (.fixed 120 false)), (109, .base (.fixed 121 false)),
  (109, .base (.fixed 122 false)), (109, .base (.fixed 124 false)), (206, .base (.fixed 131 false)), (206, .base (.fixed 133 false)), (206, .base (.fixed 134 false)),
  (168, .base (.fixed 135 false)), (206, .base (.fixed 137 false)), (206, .base (.fixed 138 false)), (168, .base (.fixed 139 false)), (206, .base (.fixed 140 false)),
  (168, .base (.fixed 141 false)), (168, .base (.fixed 142 false)), (92, .base (.fixed 143 false)), (206, .base (.fixed 145 false)), (206, .base (.fixed 146 false)),
  (168, .base (.fixed 147 false)), (206, .base (.fixed 148 false)), (168, .base (.fixed 149 false)), (168, .base (.fixed 150 false)), (92, .base (.fixed 151 false)),
  (206, .base (.fixed 152 false)), (168, .base (.fixed 153 false)), (168, .base (.fixed 154 false)), (92, .base (.fixed 155 false)), (168, .base (.fixed 156 false)),
  (92, .base (.fixed 157 false)), (92, .base (.fixed 158 false)), (217, .base (.fixed 161 false)), (217, .base (.fixed 162 false)), (182, .base (.fixed 163 false)),
  (217, .base (.fixed 164 false)), (182, .base (.fixed 165 false)), (182, .base (.fixed 166 false)), (109, .base (.fixed 167 false)), (217, .base (.fixed 168 false)),
  (182, .base (.fixed 169 false)), (182, .base (.fixed 170 false)), (109, .base (.fixed 171 false)), (182, .base (.fixed 172 false)), (109, .base (.fixed 173 false)),
  (109, .base (.fixed 174 false)), (217, .base (.fixed 176 false)), (182, .base (.fixed 177 false)), (182, .base (.fixed 178 false)), (109, .base (.fixed 179 false)),
  (182, .base (.fixed 180 false)), (109, .base (.fixed 181 false)), (109, .base (.fixed 182 false)), (182, .base (.fixed 184 false)), (109, .base (.fixed 185 false)),
  (109, .base (.fixed 186 false)), (109, .base (.fixed 188 false)), (206, .base (.fixed 193 false)), (206, .base (.fixed 194 false)), (168, .base (.fixed 195 false)),
  (206, .base (.fixed 196 false)), (168, .base (.fixed 197 false)), (168, .base (.fixed 198 false)), (92, .base (.fixed 199 false)), (206, .base (.fixed 200 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows2 : StrongLPCombo 11 := [
  (168, .base (.fixed 201 false)), (168, .base (.fixed 202 false)), (92, .base (.fixed 203 false)), (168, .base (.fixed 204 false)), (92, .base (.fixed 205 false)),
  (92, .base (.fixed 206 false)), (206, .base (.fixed 208 false)), (168, .base (.fixed 209 false)), (168, .base (.fixed 210 false)), (92, .base (.fixed 211 false)),
  (168, .base (.fixed 212 false)), (92, .base (.fixed 213 false)), (92, .base (.fixed 214 false)), (168, .base (.fixed 216 false)), (92, .base (.fixed 217 false)),
  (92, .base (.fixed 218 false)), (92, .base (.fixed 220 false)), (217, .base (.fixed 224 false)), (182, .base (.fixed 225 false)), (182, .base (.fixed 226 false)),
  (109, .base (.fixed 227 false)), (182, .base (.fixed 228 false)), (109, .base (.fixed 229 false)), (109, .base (.fixed 230 false)), (182, .base (.fixed 232 false)),
  (109, .base (.fixed 233 false)), (109, .base (.fixed 234 false)), (109, .base (.fixed 236 false)), (182, .base (.fixed 240 false)), (109, .base (.fixed 241 false)),
  (109, .base (.fixed 242 false)), (109, .base (.fixed 244 false)), (109, .base (.fixed 248 false)), (206, .base (.fixed 259 false)), (206, .base (.fixed 261 false)),
  (206, .base (.fixed 262 false)), (168, .base (.fixed 263 false)), (206, .base (.fixed 265 false)), (206, .base (.fixed 266 false)), (168, .base (.fixed 267 false)),
  (206, .base (.fixed 268 false)), (168, .base (.fixed 269 false)), (168, .base (.fixed 270 false)), (92, .base (.fixed 271 false)), (206, .base (.fixed 273 false)),
  (206, .base (.fixed 274 false)), (168, .base (.fixed 275 false)), (206, .base (.fixed 276 false)), (168, .base (.fixed 277 false)), (168, .base (.fixed 278 false)),
  (92, .base (.fixed 279 false)), (206, .base (.fixed 280 false)), (168, .base (.fixed 281 false)), (168, .base (.fixed 282 false)), (92, .base (.fixed 283 false)),
  (168, .base (.fixed 284 false)), (92, .base (.fixed 285 false)), (92, .base (.fixed 286 false)), (217, .base (.fixed 289 false)), (217, .base (.fixed 290 false)),
  (182, .base (.fixed 291 false)), (217, .base (.fixed 292 false)), (182, .base (.fixed 293 false)), (182, .base (.fixed 294 false)), (109, .base (.fixed 295 false)),
  (217, .base (.fixed 296 false)), (182, .base (.fixed 297 false)), (182, .base (.fixed 298 false)), (109, .base (.fixed 299 false)), (182, .base (.fixed 300 false)),
  (109, .base (.fixed 301 false)), (109, .base (.fixed 302 false)), (217, .base (.fixed 304 false)), (182, .base (.fixed 305 false)), (182, .base (.fixed 306 false)),
  (109, .base (.fixed 307 false)), (182, .base (.fixed 308 false)), (109, .base (.fixed 309 false)), (109, .base (.fixed 310 false)), (182, .base (.fixed 312 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows3 : StrongLPCombo 11 := [
  (109, .base (.fixed 313 false)), (109, .base (.fixed 314 false)), (109, .base (.fixed 316 false)), (206, .base (.fixed 321 false)), (206, .base (.fixed 322 false)),
  (168, .base (.fixed 323 false)), (206, .base (.fixed 324 false)), (168, .base (.fixed 325 false)), (168, .base (.fixed 326 false)), (92, .base (.fixed 327 false)),
  (206, .base (.fixed 328 false)), (168, .base (.fixed 329 false)), (168, .base (.fixed 330 false)), (92, .base (.fixed 331 false)), (168, .base (.fixed 332 false)),
  (92, .base (.fixed 333 false)), (92, .base (.fixed 334 false)), (206, .base (.fixed 336 false)), (168, .base (.fixed 337 false)), (168, .base (.fixed 338 false)),
  (92, .base (.fixed 339 false)), (168, .base (.fixed 340 false)), (92, .base (.fixed 341 false)), (92, .base (.fixed 342 false)), (168, .base (.fixed 344 false)),
  (92, .base (.fixed 345 false)), (92, .base (.fixed 346 false)), (92, .base (.fixed 348 false)), (217, .base (.fixed 352 false)), (182, .base (.fixed 353 false)),
  (182, .base (.fixed 354 false)), (109, .base (.fixed 355 false)), (182, .base (.fixed 356 false)), (109, .base (.fixed 357 false)), (109, .base (.fixed 358 false)),
  (182, .base (.fixed 360 false)), (109, .base (.fixed 361 false)), (109, .base (.fixed 362 false)), (109, .base (.fixed 364 false)), (182, .base (.fixed 368 false)),
  (109, .base (.fixed 369 false)), (109, .base (.fixed 370 false)), (109, .base (.fixed 372 false)), (109, .base (.fixed 376 false)), (206, .base (.fixed 385 false)),
  (206, .base (.fixed 386 false)), (168, .base (.fixed 387 false)), (206, .base (.fixed 388 false)), (168, .base (.fixed 389 false)), (168, .base (.fixed 390 false)),
  (92, .base (.fixed 391 false)), (206, .base (.fixed 392 false)), (168, .base (.fixed 393 false)), (168, .base (.fixed 394 false)), (92, .base (.fixed 395 false)),
  (168, .base (.fixed 396 false)), (92, .base (.fixed 397 false)), (92, .base (.fixed 398 false)), (206, .base (.fixed 400 false)), (168, .base (.fixed 401 false)),
  (168, .base (.fixed 402 false)), (92, .base (.fixed 403 false)), (168, .base (.fixed 404 false)), (92, .base (.fixed 405 false)), (92, .base (.fixed 406 false)),
  (168, .base (.fixed 408 false)), (92, .base (.fixed 409 false)), (92, .base (.fixed 410 false)), (92, .base (.fixed 412 false)), (217, .base (.fixed 416 false)),
  (182, .base (.fixed 417 false)), (182, .base (.fixed 418 false)), (109, .base (.fixed 419 false)), (182, .base (.fixed 420 false)), (109, .base (.fixed 421 false)),
  (109, .base (.fixed 422 false)), (182, .base (.fixed 424 false)), (109, .base (.fixed 425 false)), (109, .base (.fixed 426 false)), (109, .base (.fixed 428 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows4 : StrongLPCombo 11 := [
  (182, .base (.fixed 432 false)), (109, .base (.fixed 433 false)), (109, .base (.fixed 434 false)), (109, .base (.fixed 436 false)), (109, .base (.fixed 440 false)),
  (206, .base (.fixed 448 false)), (168, .base (.fixed 449 false)), (168, .base (.fixed 450 false)), (92, .base (.fixed 451 false)), (168, .base (.fixed 452 false)),
  (92, .base (.fixed 453 false)), (92, .base (.fixed 454 false)), (168, .base (.fixed 456 false)), (92, .base (.fixed 457 false)), (92, .base (.fixed 458 false)),
  (92, .base (.fixed 460 false)), (168, .base (.fixed 464 false)), (92, .base (.fixed 465 false)), (92, .base (.fixed 466 false)), (92, .base (.fixed 468 false)),
  (92, .base (.fixed 472 false)), (182, .base (.fixed 480 false)), (109, .base (.fixed 481 false)), (109, .base (.fixed 482 false)), (109, .base (.fixed 484 false)),
  (109, .base (.fixed 488 false)), (109, .base (.fixed 496 false)), (206, .base (.fixed 515 false)), (206, .base (.fixed 517 false)), (206, .base (.fixed 518 false)),
  (168, .base (.fixed 519 false)), (206, .base (.fixed 521 false)), (206, .base (.fixed 522 false)), (168, .base (.fixed 523 false)), (206, .base (.fixed 524 false)),
  (168, .base (.fixed 525 false)), (168, .base (.fixed 526 false)), (92, .base (.fixed 527 false)), (206, .base (.fixed 529 false)), (206, .base (.fixed 530 false)),
  (168, .base (.fixed 531 false)), (206, .base (.fixed 532 false)), (168, .base (.fixed 533 false)), (168, .base (.fixed 534 false)), (92, .base (.fixed 535 false)),
  (206, .base (.fixed 536 false)), (168, .base (.fixed 537 false)), (168, .base (.fixed 538 false)), (92, .base (.fixed 539 false)), (168, .base (.fixed 540 false)),
  (92, .base (.fixed 541 false)), (92, .base (.fixed 542 false)), (217, .base (.fixed 545 false)), (217, .base (.fixed 546 false)), (182, .base (.fixed 547 false)),
  (217, .base (.fixed 548 false)), (182, .base (.fixed 549 false)), (182, .base (.fixed 550 false)), (109, .base (.fixed 551 false)), (217, .base (.fixed 552 false)),
  (182, .base (.fixed 553 false)), (182, .base (.fixed 554 false)), (109, .base (.fixed 555 false)), (182, .base (.fixed 556 false)), (109, .base (.fixed 557 false)),
  (109, .base (.fixed 558 false)), (217, .base (.fixed 560 false)), (182, .base (.fixed 561 false)), (182, .base (.fixed 562 false)), (109, .base (.fixed 563 false)),
  (182, .base (.fixed 564 false)), (109, .base (.fixed 565 false)), (109, .base (.fixed 566 false)), (182, .base (.fixed 568 false)), (109, .base (.fixed 569 false)),
  (109, .base (.fixed 570 false)), (109, .base (.fixed 572 false)), (206, .base (.fixed 577 false)), (206, .base (.fixed 578 false)), (168, .base (.fixed 579 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows5 : StrongLPCombo 11 := [
  (206, .base (.fixed 580 false)), (168, .base (.fixed 581 false)), (168, .base (.fixed 582 false)), (92, .base (.fixed 583 false)), (206, .base (.fixed 584 false)),
  (168, .base (.fixed 585 false)), (168, .base (.fixed 586 false)), (92, .base (.fixed 587 false)), (168, .base (.fixed 588 false)), (92, .base (.fixed 589 false)),
  (92, .base (.fixed 590 false)), (206, .base (.fixed 592 false)), (168, .base (.fixed 593 false)), (168, .base (.fixed 594 false)), (92, .base (.fixed 595 false)),
  (168, .base (.fixed 596 false)), (92, .base (.fixed 597 false)), (92, .base (.fixed 598 false)), (168, .base (.fixed 600 false)), (92, .base (.fixed 601 false)),
  (92, .base (.fixed 602 false)), (92, .base (.fixed 604 false)), (217, .base (.fixed 608 false)), (182, .base (.fixed 609 false)), (182, .base (.fixed 610 false)),
  (109, .base (.fixed 611 false)), (182, .base (.fixed 612 false)), (109, .base (.fixed 613 false)), (109, .base (.fixed 614 false)), (182, .base (.fixed 616 false)),
  (109, .base (.fixed 617 false)), (109, .base (.fixed 618 false)), (109, .base (.fixed 620 false)), (182, .base (.fixed 624 false)), (109, .base (.fixed 625 false)),
  (109, .base (.fixed 626 false)), (109, .base (.fixed 628 false)), (109, .base (.fixed 632 false)), (206, .base (.fixed 641 false)), (206, .base (.fixed 642 false)),
  (168, .base (.fixed 643 false)), (206, .base (.fixed 644 false)), (168, .base (.fixed 645 false)), (168, .base (.fixed 646 false)), (92, .base (.fixed 647 false)),
  (206, .base (.fixed 648 false)), (168, .base (.fixed 649 false)), (168, .base (.fixed 650 false)), (92, .base (.fixed 651 false)), (168, .base (.fixed 652 false)),
  (92, .base (.fixed 653 false)), (92, .base (.fixed 654 false)), (206, .base (.fixed 656 false)), (168, .base (.fixed 657 false)), (168, .base (.fixed 658 false)),
  (92, .base (.fixed 659 false)), (168, .base (.fixed 660 false)), (92, .base (.fixed 661 false)), (92, .base (.fixed 662 false)), (168, .base (.fixed 664 false)),
  (92, .base (.fixed 665 false)), (92, .base (.fixed 666 false)), (92, .base (.fixed 668 false)), (217, .base (.fixed 672 false)), (182, .base (.fixed 673 false)),
  (182, .base (.fixed 674 false)), (109, .base (.fixed 675 false)), (182, .base (.fixed 676 false)), (109, .base (.fixed 677 false)), (109, .base (.fixed 678 false)),
  (182, .base (.fixed 680 false)), (109, .base (.fixed 681 false)), (109, .base (.fixed 682 false)), (109, .base (.fixed 684 false)), (182, .base (.fixed 688 false)),
  (109, .base (.fixed 689 false)), (109, .base (.fixed 690 false)), (109, .base (.fixed 692 false)), (109, .base (.fixed 696 false)), (206, .base (.fixed 704 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows6 : StrongLPCombo 11 := [
  (168, .base (.fixed 705 false)), (168, .base (.fixed 706 false)), (92, .base (.fixed 707 false)), (168, .base (.fixed 708 false)), (92, .base (.fixed 709 false)),
  (92, .base (.fixed 710 false)), (168, .base (.fixed 712 false)), (92, .base (.fixed 713 false)), (92, .base (.fixed 714 false)), (92, .base (.fixed 716 false)),
  (168, .base (.fixed 720 false)), (92, .base (.fixed 721 false)), (92, .base (.fixed 722 false)), (92, .base (.fixed 724 false)), (92, .base (.fixed 728 false)),
  (182, .base (.fixed 736 false)), (109, .base (.fixed 737 false)), (109, .base (.fixed 738 false)), (109, .base (.fixed 740 false)), (109, .base (.fixed 744 false)),
  (109, .base (.fixed 752 false)), (206, .base (.fixed 769 false)), (206, .base (.fixed 770 false)), (168, .base (.fixed 771 false)), (206, .base (.fixed 772 false)),
  (168, .base (.fixed 773 false)), (168, .base (.fixed 774 false)), (92, .base (.fixed 775 false)), (206, .base (.fixed 776 false)), (168, .base (.fixed 777 false)),
  (168, .base (.fixed 778 false)), (92, .base (.fixed 779 false)), (168, .base (.fixed 780 false)), (92, .base (.fixed 781 false)), (92, .base (.fixed 782 false)),
  (206, .base (.fixed 784 false)), (168, .base (.fixed 785 false)), (168, .base (.fixed 786 false)), (92, .base (.fixed 787 false)), (168, .base (.fixed 788 false)),
  (92, .base (.fixed 789 false)), (92, .base (.fixed 790 false)), (168, .base (.fixed 792 false)), (92, .base (.fixed 793 false)), (92, .base (.fixed 794 false)),
  (92, .base (.fixed 796 false)), (217, .base (.fixed 800 false)), (182, .base (.fixed 801 false)), (182, .base (.fixed 802 false)), (109, .base (.fixed 803 false)),
  (182, .base (.fixed 804 false)), (109, .base (.fixed 805 false)), (109, .base (.fixed 806 false)), (182, .base (.fixed 808 false)), (109, .base (.fixed 809 false)),
  (109, .base (.fixed 810 false)), (109, .base (.fixed 812 false)), (182, .base (.fixed 816 false)), (109, .base (.fixed 817 false)), (109, .base (.fixed 818 false)),
  (109, .base (.fixed 820 false)), (109, .base (.fixed 824 false)), (206, .base (.fixed 832 false)), (168, .base (.fixed 833 false)), (168, .base (.fixed 834 false)),
  (92, .base (.fixed 835 false)), (168, .base (.fixed 836 false)), (92, .base (.fixed 837 false)), (92, .base (.fixed 838 false)), (168, .base (.fixed 840 false)),
  (92, .base (.fixed 841 false)), (92, .base (.fixed 842 false)), (92, .base (.fixed 844 false)), (168, .base (.fixed 848 false)), (92, .base (.fixed 849 false)),
  (92, .base (.fixed 850 false)), (92, .base (.fixed 852 false)), (92, .base (.fixed 856 false)), (182, .base (.fixed 864 false)), (109, .base (.fixed 865 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows7 : StrongLPCombo 11 := [
  (109, .base (.fixed 866 false)), (109, .base (.fixed 868 false)), (109, .base (.fixed 872 false)), (109, .base (.fixed 880 false)), (206, .base (.fixed 896 false)),
  (168, .base (.fixed 897 false)), (168, .base (.fixed 898 false)), (92, .base (.fixed 899 false)), (168, .base (.fixed 900 false)), (92, .base (.fixed 901 false)),
  (92, .base (.fixed 902 false)), (168, .base (.fixed 904 false)), (92, .base (.fixed 905 false)), (92, .base (.fixed 906 false)), (92, .base (.fixed 908 false)),
  (168, .base (.fixed 912 false)), (92, .base (.fixed 913 false)), (92, .base (.fixed 914 false)), (92, .base (.fixed 916 false)), (92, .base (.fixed 920 false)),
  (182, .base (.fixed 928 false)), (109, .base (.fixed 929 false)), (109, .base (.fixed 930 false)), (109, .base (.fixed 932 false)), (109, .base (.fixed 936 false)),
  (109, .base (.fixed 944 false)), (168, .base (.fixed 960 false)), (92, .base (.fixed 961 false)), (92, .base (.fixed 962 false)), (92, .base (.fixed 964 false)),
  (92, .base (.fixed 968 false)), (92, .base (.fixed 976 false)), (109, .base (.fixed 992 false)), (806, .base (.known 1023)), (206, .base (.fixed 1027 false)),
  (206, .base (.fixed 1029 false)), (206, .base (.fixed 1030 false)), (168, .base (.fixed 1031 false)), (206, .base (.fixed 1033 false)), (206, .base (.fixed 1034 false)),
  (168, .base (.fixed 1035 false)), (206, .base (.fixed 1036 false)), (168, .base (.fixed 1037 false)), (168, .base (.fixed 1038 false)), (92, .base (.fixed 1039 false)),
  (206, .base (.fixed 1041 false)), (206, .base (.fixed 1042 false)), (168, .base (.fixed 1043 false)), (206, .base (.fixed 1044 false)), (168, .base (.fixed 1045 false)),
  (168, .base (.fixed 1046 false)), (92, .base (.fixed 1047 false)), (206, .base (.fixed 1048 false)), (168, .base (.fixed 1049 false)), (168, .base (.fixed 1050 false)),
  (92, .base (.fixed 1051 false)), (168, .base (.fixed 1052 false)), (92, .base (.fixed 1053 false)), (92, .base (.fixed 1054 false)), (217, .base (.fixed 1057 false)),
  (217, .base (.fixed 1058 false)), (182, .base (.fixed 1059 false)), (217, .base (.fixed 1060 false)), (182, .base (.fixed 1061 false)), (182, .base (.fixed 1062 false)),
  (109, .base (.fixed 1063 false)), (217, .base (.fixed 1064 false)), (182, .base (.fixed 1065 false)), (182, .base (.fixed 1066 false)), (109, .base (.fixed 1067 false)),
  (182, .base (.fixed 1068 false)), (109, .base (.fixed 1069 false)), (109, .base (.fixed 1070 false)), (217, .base (.fixed 1072 false)), (182, .base (.fixed 1073 false)),
  (182, .base (.fixed 1074 false)), (109, .base (.fixed 1075 false)), (182, .base (.fixed 1076 false)), (109, .base (.fixed 1077 false)), (109, .base (.fixed 1078 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows8 : StrongLPCombo 11 := [
  (182, .base (.fixed 1080 false)), (109, .base (.fixed 1081 false)), (109, .base (.fixed 1082 false)), (109, .base (.fixed 1084 false)), (206, .base (.fixed 1089 false)),
  (206, .base (.fixed 1090 false)), (168, .base (.fixed 1091 false)), (206, .base (.fixed 1092 false)), (168, .base (.fixed 1093 false)), (168, .base (.fixed 1094 false)),
  (92, .base (.fixed 1095 false)), (206, .base (.fixed 1096 false)), (168, .base (.fixed 1097 false)), (168, .base (.fixed 1098 false)), (92, .base (.fixed 1099 false)),
  (168, .base (.fixed 1100 false)), (92, .base (.fixed 1101 false)), (92, .base (.fixed 1102 false)), (206, .base (.fixed 1104 false)), (168, .base (.fixed 1105 false)),
  (168, .base (.fixed 1106 false)), (92, .base (.fixed 1107 false)), (168, .base (.fixed 1108 false)), (92, .base (.fixed 1109 false)), (92, .base (.fixed 1110 false)),
  (168, .base (.fixed 1112 false)), (92, .base (.fixed 1113 false)), (92, .base (.fixed 1114 false)), (92, .base (.fixed 1116 false)), (217, .base (.fixed 1120 false)),
  (182, .base (.fixed 1121 false)), (182, .base (.fixed 1122 false)), (109, .base (.fixed 1123 false)), (182, .base (.fixed 1124 false)), (109, .base (.fixed 1125 false)),
  (109, .base (.fixed 1126 false)), (182, .base (.fixed 1128 false)), (109, .base (.fixed 1129 false)), (109, .base (.fixed 1130 false)), (109, .base (.fixed 1132 false)),
  (182, .base (.fixed 1136 false)), (109, .base (.fixed 1137 false)), (109, .base (.fixed 1138 false)), (109, .base (.fixed 1140 false)), (109, .base (.fixed 1144 false)),
  (206, .base (.fixed 1153 false)), (206, .base (.fixed 1154 false)), (168, .base (.fixed 1155 false)), (206, .base (.fixed 1156 false)), (168, .base (.fixed 1157 false)),
  (168, .base (.fixed 1158 false)), (92, .base (.fixed 1159 false)), (206, .base (.fixed 1160 false)), (168, .base (.fixed 1161 false)), (168, .base (.fixed 1162 false)),
  (92, .base (.fixed 1163 false)), (168, .base (.fixed 1164 false)), (92, .base (.fixed 1165 false)), (92, .base (.fixed 1166 false)), (206, .base (.fixed 1168 false)),
  (168, .base (.fixed 1169 false)), (168, .base (.fixed 1170 false)), (92, .base (.fixed 1171 false)), (168, .base (.fixed 1172 false)), (92, .base (.fixed 1173 false)),
  (92, .base (.fixed 1174 false)), (168, .base (.fixed 1176 false)), (92, .base (.fixed 1177 false)), (92, .base (.fixed 1178 false)), (92, .base (.fixed 1180 false)),
  (217, .base (.fixed 1184 false)), (182, .base (.fixed 1185 false)), (182, .base (.fixed 1186 false)), (109, .base (.fixed 1187 false)), (182, .base (.fixed 1188 false)),
  (109, .base (.fixed 1189 false)), (109, .base (.fixed 1190 false)), (182, .base (.fixed 1192 false)), (109, .base (.fixed 1193 false)), (109, .base (.fixed 1194 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows9 : StrongLPCombo 11 := [
  (109, .base (.fixed 1196 false)), (182, .base (.fixed 1200 false)), (109, .base (.fixed 1201 false)), (109, .base (.fixed 1202 false)), (109, .base (.fixed 1204 false)),
  (109, .base (.fixed 1208 false)), (206, .base (.fixed 1216 false)), (168, .base (.fixed 1217 false)), (168, .base (.fixed 1218 false)), (92, .base (.fixed 1219 false)),
  (168, .base (.fixed 1220 false)), (92, .base (.fixed 1221 false)), (92, .base (.fixed 1222 false)), (168, .base (.fixed 1224 false)), (92, .base (.fixed 1225 false)),
  (92, .base (.fixed 1226 false)), (92, .base (.fixed 1228 false)), (168, .base (.fixed 1232 false)), (92, .base (.fixed 1233 false)), (92, .base (.fixed 1234 false)),
  (92, .base (.fixed 1236 false)), (92, .base (.fixed 1240 false)), (182, .base (.fixed 1248 false)), (109, .base (.fixed 1249 false)), (109, .base (.fixed 1250 false)),
  (109, .base (.fixed 1252 false)), (109, .base (.fixed 1256 false)), (109, .base (.fixed 1264 false)), (206, .base (.fixed 1281 false)), (206, .base (.fixed 1282 false)),
  (168, .base (.fixed 1283 false)), (206, .base (.fixed 1284 false)), (168, .base (.fixed 1285 false)), (168, .base (.fixed 1286 false)), (92, .base (.fixed 1287 false)),
  (206, .base (.fixed 1288 false)), (168, .base (.fixed 1289 false)), (168, .base (.fixed 1290 false)), (92, .base (.fixed 1291 false)), (168, .base (.fixed 1292 false)),
  (92, .base (.fixed 1293 false)), (92, .base (.fixed 1294 false)), (206, .base (.fixed 1296 false)), (168, .base (.fixed 1297 false)), (168, .base (.fixed 1298 false)),
  (92, .base (.fixed 1299 false)), (168, .base (.fixed 1300 false)), (92, .base (.fixed 1301 false)), (92, .base (.fixed 1302 false)), (168, .base (.fixed 1304 false)),
  (92, .base (.fixed 1305 false)), (92, .base (.fixed 1306 false)), (92, .base (.fixed 1308 false)), (217, .base (.fixed 1312 false)), (182, .base (.fixed 1313 false)),
  (182, .base (.fixed 1314 false)), (109, .base (.fixed 1315 false)), (182, .base (.fixed 1316 false)), (109, .base (.fixed 1317 false)), (109, .base (.fixed 1318 false)),
  (182, .base (.fixed 1320 false)), (109, .base (.fixed 1321 false)), (109, .base (.fixed 1322 false)), (109, .base (.fixed 1324 false)), (182, .base (.fixed 1328 false)),
  (109, .base (.fixed 1329 false)), (109, .base (.fixed 1330 false)), (109, .base (.fixed 1332 false)), (109, .base (.fixed 1336 false)), (206, .base (.fixed 1344 false)),
  (168, .base (.fixed 1345 false)), (168, .base (.fixed 1346 false)), (92, .base (.fixed 1347 false)), (168, .base (.fixed 1348 false)), (92, .base (.fixed 1349 false)),
  (92, .base (.fixed 1350 false)), (168, .base (.fixed 1352 false)), (92, .base (.fixed 1353 false)), (92, .base (.fixed 1354 false)), (92, .base (.fixed 1356 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows10 : StrongLPCombo 11 := [
  (168, .base (.fixed 1360 false)), (92, .base (.fixed 1361 false)), (92, .base (.fixed 1362 false)), (92, .base (.fixed 1364 false)), (92, .base (.fixed 1368 false)),
  (182, .base (.fixed 1376 false)), (109, .base (.fixed 1377 false)), (109, .base (.fixed 1378 false)), (109, .base (.fixed 1380 false)), (109, .base (.fixed 1384 false)),
  (109, .base (.fixed 1392 false)), (206, .base (.fixed 1408 false)), (168, .base (.fixed 1409 false)), (168, .base (.fixed 1410 false)), (92, .base (.fixed 1411 false)),
  (168, .base (.fixed 1412 false)), (92, .base (.fixed 1413 false)), (92, .base (.fixed 1414 false)), (168, .base (.fixed 1416 false)), (92, .base (.fixed 1417 false)),
  (92, .base (.fixed 1418 false)), (92, .base (.fixed 1420 false)), (168, .base (.fixed 1424 false)), (92, .base (.fixed 1425 false)), (92, .base (.fixed 1426 false)),
  (92, .base (.fixed 1428 false)), (92, .base (.fixed 1432 false)), (182, .base (.fixed 1440 false)), (109, .base (.fixed 1441 false)), (109, .base (.fixed 1442 false)),
  (109, .base (.fixed 1444 false)), (109, .base (.fixed 1448 false)), (109, .base (.fixed 1456 false)), (168, .base (.fixed 1472 false)), (92, .base (.fixed 1473 false)),
  (92, .base (.fixed 1474 false)), (92, .base (.fixed 1476 false)), (92, .base (.fixed 1480 false)), (92, .base (.fixed 1488 false)), (109, .base (.fixed 1504 false)),
  (806, .base (.known 1535)), (206, .base (.fixed 1537 false)), (206, .base (.fixed 1538 false)), (168, .base (.fixed 1539 false)), (206, .base (.fixed 1540 false)),
  (168, .base (.fixed 1541 false)), (168, .base (.fixed 1542 false)), (92, .base (.fixed 1543 false)), (206, .base (.fixed 1544 false)), (168, .base (.fixed 1545 false)),
  (168, .base (.fixed 1546 false)), (92, .base (.fixed 1547 false)), (168, .base (.fixed 1548 false)), (92, .base (.fixed 1549 false)), (92, .base (.fixed 1550 false)),
  (206, .base (.fixed 1552 false)), (168, .base (.fixed 1553 false)), (168, .base (.fixed 1554 false)), (92, .base (.fixed 1555 false)), (168, .base (.fixed 1556 false)),
  (92, .base (.fixed 1557 false)), (92, .base (.fixed 1558 false)), (168, .base (.fixed 1560 false)), (92, .base (.fixed 1561 false)), (92, .base (.fixed 1562 false)),
  (92, .base (.fixed 1564 false)), (217, .base (.fixed 1568 false)), (182, .base (.fixed 1569 false)), (182, .base (.fixed 1570 false)), (109, .base (.fixed 1571 false)),
  (182, .base (.fixed 1572 false)), (109, .base (.fixed 1573 false)), (109, .base (.fixed 1574 false)), (182, .base (.fixed 1576 false)), (109, .base (.fixed 1577 false)),
  (109, .base (.fixed 1578 false)), (109, .base (.fixed 1580 false)), (182, .base (.fixed 1584 false)), (109, .base (.fixed 1585 false)), (109, .base (.fixed 1586 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows11 : StrongLPCombo 11 := [
  (109, .base (.fixed 1588 false)), (109, .base (.fixed 1592 false)), (206, .base (.fixed 1600 false)), (168, .base (.fixed 1601 false)), (168, .base (.fixed 1602 false)),
  (92, .base (.fixed 1603 false)), (168, .base (.fixed 1604 false)), (92, .base (.fixed 1605 false)), (92, .base (.fixed 1606 false)), (168, .base (.fixed 1608 false)),
  (92, .base (.fixed 1609 false)), (92, .base (.fixed 1610 false)), (92, .base (.fixed 1612 false)), (168, .base (.fixed 1616 false)), (92, .base (.fixed 1617 false)),
  (92, .base (.fixed 1618 false)), (92, .base (.fixed 1620 false)), (92, .base (.fixed 1624 false)), (182, .base (.fixed 1632 false)), (109, .base (.fixed 1633 false)),
  (109, .base (.fixed 1634 false)), (109, .base (.fixed 1636 false)), (109, .base (.fixed 1640 false)), (109, .base (.fixed 1648 false)), (206, .base (.fixed 1664 false)),
  (168, .base (.fixed 1665 false)), (168, .base (.fixed 1666 false)), (92, .base (.fixed 1667 false)), (168, .base (.fixed 1668 false)), (92, .base (.fixed 1669 false)),
  (92, .base (.fixed 1670 false)), (168, .base (.fixed 1672 false)), (92, .base (.fixed 1673 false)), (92, .base (.fixed 1674 false)), (92, .base (.fixed 1676 false)),
  (168, .base (.fixed 1680 false)), (92, .base (.fixed 1681 false)), (92, .base (.fixed 1682 false)), (92, .base (.fixed 1684 false)), (92, .base (.fixed 1688 false)),
  (182, .base (.fixed 1696 false)), (109, .base (.fixed 1697 false)), (109, .base (.fixed 1698 false)), (109, .base (.fixed 1700 false)), (109, .base (.fixed 1704 false)),
  (109, .base (.fixed 1712 false)), (168, .base (.fixed 1728 false)), (92, .base (.fixed 1729 false)), (92, .base (.fixed 1730 false)), (92, .base (.fixed 1732 false)),
  (92, .base (.fixed 1736 false)), (92, .base (.fixed 1744 false)), (109, .base (.fixed 1760 false)), (806, .base (.known 1791)), (206, .base (.fixed 1792 false)),
  (168, .base (.fixed 1793 false)), (168, .base (.fixed 1794 false)), (92, .base (.fixed 1795 false)), (168, .base (.fixed 1796 false)), (92, .base (.fixed 1797 false)),
  (92, .base (.fixed 1798 false)), (168, .base (.fixed 1800 false)), (92, .base (.fixed 1801 false)), (92, .base (.fixed 1802 false)), (92, .base (.fixed 1804 false)),
  (168, .base (.fixed 1808 false)), (92, .base (.fixed 1809 false)), (92, .base (.fixed 1810 false)), (92, .base (.fixed 1812 false)), (92, .base (.fixed 1816 false)),
  (182, .base (.fixed 1824 false)), (109, .base (.fixed 1825 false)), (109, .base (.fixed 1826 false)), (109, .base (.fixed 1828 false)), (109, .base (.fixed 1832 false)),
  (109, .base (.fixed 1840 false)), (168, .base (.fixed 1856 false)), (92, .base (.fixed 1857 false)), (92, .base (.fixed 1858 false)), (92, .base (.fixed 1860 false))]

def cardinalityElevenReplayNoTriplesLeaf2Rows12 : StrongLPCombo 11 := [
  (92, .base (.fixed 1864 false)), (92, .base (.fixed 1872 false)), (109, .base (.fixed 1888 false)), (806, .base (.known 1919)), (168, .base (.fixed 1920 false)),
  (92, .base (.fixed 1921 false)), (92, .base (.fixed 1922 false)), (92, .base (.fixed 1924 false)), (92, .base (.fixed 1928 false)), (92, .base (.fixed 1936 false)),
  (109, .base (.fixed 1952 false)), (806, .base (.known 1983)), (92, .base (.fixed 1984 false)), (838, .base (.known 2015)), (806, .base (.known 2031)),
  (806, .base (.known 2039)), (806, .base (.known 2043)), (806, .base (.known 2045)), (806, .base (.known 2046)), (1100, .base (.known 2047))]

def cardinalityElevenReplayNoTriplesRows2 : StrongLPCombo 11 := cardinalityElevenReplayNoTriplesLeaf2Rows0 ++ cardinalityElevenReplayNoTriplesLeaf2Rows1 ++ cardinalityElevenReplayNoTriplesLeaf2Rows2 ++ cardinalityElevenReplayNoTriplesLeaf2Rows3 ++ cardinalityElevenReplayNoTriplesLeaf2Rows4 ++ cardinalityElevenReplayNoTriplesLeaf2Rows5 ++ cardinalityElevenReplayNoTriplesLeaf2Rows6 ++ cardinalityElevenReplayNoTriplesLeaf2Rows7 ++ cardinalityElevenReplayNoTriplesLeaf2Rows8 ++ cardinalityElevenReplayNoTriplesLeaf2Rows9 ++ cardinalityElevenReplayNoTriplesLeaf2Rows10 ++ cardinalityElevenReplayNoTriplesLeaf2Rows11 ++ cardinalityElevenReplayNoTriplesLeaf2Rows12


end UnionClosedBoundary.FiniteMask
