import Erdos556.FiveDenseCNF

/-! Concrete, trimmed C₅ input clauses, in the order of compact.cnf. -/
namespace Erdos556.FiveDense
open Std.Sat

/-- DIMACS numbering of upper-triangular pairs, starting at one. -/
def eid (a b : V) : Nat :=
  let u := min a.val b.val
  let v := max a.val b.val
  (u * (33 - u)) / 2 + v - u

private def slot (a b : Nat) : V := ⟨(a >>> (5*b)) % 32 % 17, by omega⟩

private def noDup (m code : Nat) : Prop :=
  Function.Injective (fun i : Fin m => slot code i.val)
instance (m code : Nat) : Decidable (noDup m code) := by unfold noDup; infer_instance


private def directEdge (v : Nat) : Wire :=
  (if v < 69 then (if v < 35 then (if v < 18 then (if v < 9 then (if v < 5 then (if v < 3 then (if v < 2 then .edge (0,1) else .edge (0,2)) else (if v < 4 then .edge (0,3) else .edge (0,4))) else (if v < 7 then (if v < 6 then .edge (0,5) else .edge (0,6)) else (if v < 8 then .edge (0,7) else .edge (0,8)))) else (if v < 13 then (if v < 11 then (if v < 10 then .edge (0,9) else .edge (0,10)) else (if v < 12 then .edge (0,11) else .edge (0,12))) else (if v < 15 then (if v < 14 then .edge (0,13) else .edge (0,14)) else (if v < 16 then .edge (0,15) else (if v < 17 then .edge (0,16) else .edge (1,2)))))) else (if v < 26 then (if v < 22 then (if v < 20 then (if v < 19 then .edge (1,3) else .edge (1,4)) else (if v < 21 then .edge (1,5) else .edge (1,6))) else (if v < 24 then (if v < 23 then .edge (1,7) else .edge (1,8)) else (if v < 25 then .edge (1,9) else .edge (1,10)))) else (if v < 30 then (if v < 28 then (if v < 27 then .edge (1,11) else .edge (1,12)) else (if v < 29 then .edge (1,13) else .edge (1,14))) else (if v < 32 then (if v < 31 then .edge (1,15) else .edge (1,16)) else (if v < 33 then .edge (2,3) else (if v < 34 then .edge (2,4) else .edge (2,5))))))) else (if v < 52 then (if v < 43 then (if v < 39 then (if v < 37 then (if v < 36 then .edge (2,6) else .edge (2,7)) else (if v < 38 then .edge (2,8) else .edge (2,9))) else (if v < 41 then (if v < 40 then .edge (2,10) else .edge (2,11)) else (if v < 42 then .edge (2,12) else .edge (2,13)))) else (if v < 47 then (if v < 45 then (if v < 44 then .edge (2,14) else .edge (2,15)) else (if v < 46 then .edge (2,16) else .edge (3,4))) else (if v < 49 then (if v < 48 then .edge (3,5) else .edge (3,6)) else (if v < 50 then .edge (3,7) else (if v < 51 then .edge (3,8) else .edge (3,9)))))) else (if v < 60 then (if v < 56 then (if v < 54 then (if v < 53 then .edge (3,10) else .edge (3,11)) else (if v < 55 then .edge (3,12) else .edge (3,13))) else (if v < 58 then (if v < 57 then .edge (3,14) else .edge (3,15)) else (if v < 59 then .edge (3,16) else .edge (4,5)))) else (if v < 64 then (if v < 62 then (if v < 61 then .edge (4,6) else .edge (4,7)) else (if v < 63 then .edge (4,8) else .edge (4,9))) else (if v < 66 then (if v < 65 then .edge (4,10) else .edge (4,11)) else (if v < 67 then .edge (4,12) else (if v < 68 then .edge (4,13) else .edge (4,14)))))))) else (if v < 103 then (if v < 86 then (if v < 77 then (if v < 73 then (if v < 71 then (if v < 70 then .edge (4,15) else .edge (4,16)) else (if v < 72 then .edge (5,6) else .edge (5,7))) else (if v < 75 then (if v < 74 then .edge (5,8) else .edge (5,9)) else (if v < 76 then .edge (5,10) else .edge (5,11)))) else (if v < 81 then (if v < 79 then (if v < 78 then .edge (5,12) else .edge (5,13)) else (if v < 80 then .edge (5,14) else .edge (5,15))) else (if v < 83 then (if v < 82 then .edge (5,16) else .edge (6,7)) else (if v < 84 then .edge (6,8) else (if v < 85 then .edge (6,9) else .edge (6,10)))))) else (if v < 94 then (if v < 90 then (if v < 88 then (if v < 87 then .edge (6,11) else .edge (6,12)) else (if v < 89 then .edge (6,13) else .edge (6,14))) else (if v < 92 then (if v < 91 then .edge (6,15) else .edge (6,16)) else (if v < 93 then .edge (7,8) else .edge (7,9)))) else (if v < 98 then (if v < 96 then (if v < 95 then .edge (7,10) else .edge (7,11)) else (if v < 97 then .edge (7,12) else .edge (7,13))) else (if v < 100 then (if v < 99 then .edge (7,14) else .edge (7,15)) else (if v < 101 then .edge (7,16) else (if v < 102 then .edge (8,9) else .edge (8,10))))))) else (if v < 120 then (if v < 111 then (if v < 107 then (if v < 105 then (if v < 104 then .edge (8,11) else .edge (8,12)) else (if v < 106 then .edge (8,13) else .edge (8,14))) else (if v < 109 then (if v < 108 then .edge (8,15) else .edge (8,16)) else (if v < 110 then .edge (9,10) else .edge (9,11)))) else (if v < 115 then (if v < 113 then (if v < 112 then .edge (9,12) else .edge (9,13)) else (if v < 114 then .edge (9,14) else .edge (9,15))) else (if v < 117 then (if v < 116 then .edge (9,16) else .edge (10,11)) else (if v < 118 then .edge (10,12) else (if v < 119 then .edge (10,13) else .edge (10,14)))))) else (if v < 128 then (if v < 124 then (if v < 122 then (if v < 121 then .edge (10,15) else .edge (10,16)) else (if v < 123 then .edge (11,12) else .edge (11,13))) else (if v < 126 then (if v < 125 then .edge (11,14) else .edge (11,15)) else (if v < 127 then .edge (11,16) else .edge (12,13)))) else (if v < 132 then (if v < 130 then (if v < 129 then .edge (12,14) else .edge (12,15)) else (if v < 131 then .edge (12,16) else .edge (13,14))) else (if v < 134 then (if v < 133 then .edge (13,15) else .edge (13,16)) else (if v < 135 then .edge (14,15) else (if v < 136 then .edge (14,16) else .edge (15,16)))))))))
private def B1103 : List Pair := [(0, 1)] ++ [(0, 2)]
private def B1098 : List Pair := B1103 ++ [(0, 3)]
private def B1101 : List Pair := [(0, 4)] ++ [(0, 5)]
private def B1085 : List Pair := B1098 ++ B1101
private def B1094 : List Pair := [(0, 6)] ++ [(0, 7)]
private def B1096 : List Pair := [(0, 8)] ++ [(0, 9)]
private def B1090 : List Pair := B1094 ++ B1096
private def B1052 : List Pair := B1085 ++ B1090
private def B1081 : List Pair := [(0, 10)] ++ [(0, 11)]
private def B1083 : List Pair := [(0, 12)] ++ [(0, 13)]
private def B1069 : List Pair := B1081 ++ B1083
private def B1077 : List Pair := [(0, 14)] ++ [(0, 15)]
private def B1079 : List Pair := [(0, 16)] ++ [(1, 2)]
private def B1073 : List Pair := B1077 ++ B1079
private def B1061 : List Pair := B1069 ++ B1073
private def B965 : List Pair := B1052 ++ B1061
private def B1050 : List Pair := [(1, 3)] ++ [(1, 4)]
private def B1045 : List Pair := B1050 ++ [(1, 5)]
private def B1048 : List Pair := [(1, 6)] ++ [(1, 7)]
private def B1032 : List Pair := B1045 ++ B1048
private def B1041 : List Pair := [(1, 8)] ++ [(1, 9)]
private def B1043 : List Pair := [(1, 10)] ++ [(1, 11)]
private def B1037 : List Pair := B1041 ++ B1043
private def B999 : List Pair := B1032 ++ B1037
private def B1028 : List Pair := [(1, 12)] ++ [(1, 13)]
private def B1030 : List Pair := [(1, 14)] ++ [(1, 15)]
private def B1016 : List Pair := B1028 ++ B1030
private def B1024 : List Pair := [(1, 16)] ++ [(2, 3)]
private def B1026 : List Pair := [(2, 4)] ++ [(2, 5)]
private def B1020 : List Pair := B1024 ++ B1026
private def B1008 : List Pair := B1016 ++ B1020
private def B982 : List Pair := B999 ++ B1008
private def B757 : List Pair := B965 ++ B982
private def B963 : List Pair := [(2, 6)] ++ [(2, 7)]
private def B958 : List Pair := B963 ++ [(2, 8)]
private def B961 : List Pair := [(2, 9)] ++ [(2, 10)]
private def B945 : List Pair := B958 ++ B961
private def B954 : List Pair := [(2, 11)] ++ [(2, 12)]
private def B956 : List Pair := [(2, 13)] ++ [(2, 14)]
private def B950 : List Pair := B954 ++ B956
private def B912 : List Pair := B945 ++ B950
private def B941 : List Pair := [(2, 15)] ++ [(2, 16)]
private def B943 : List Pair := [(3, 4)] ++ [(3, 5)]
private def B929 : List Pair := B941 ++ B943
private def B937 : List Pair := [(3, 6)] ++ [(3, 7)]
private def B939 : List Pair := [(3, 8)] ++ [(3, 9)]
private def B933 : List Pair := B937 ++ B939
private def B921 : List Pair := B929 ++ B933
private def B825 : List Pair := B912 ++ B921
private def B910 : List Pair := [(3, 10)] ++ [(3, 11)]
private def B905 : List Pair := B910 ++ [(3, 12)]
private def B908 : List Pair := [(3, 13)] ++ [(3, 14)]
private def B892 : List Pair := B905 ++ B908
private def B901 : List Pair := [(3, 15)] ++ [(3, 16)]
private def B903 : List Pair := [(4, 5)] ++ [(4, 6)]
private def B897 : List Pair := B901 ++ B903
private def B859 : List Pair := B892 ++ B897
private def B888 : List Pair := [(4, 7)] ++ [(4, 8)]
private def B890 : List Pair := [(4, 9)] ++ [(4, 10)]
private def B876 : List Pair := B888 ++ B890
private def B884 : List Pair := [(4, 11)] ++ [(4, 12)]
private def B886 : List Pair := [(4, 13)] ++ [(4, 14)]
private def B880 : List Pair := B884 ++ B886
private def B868 : List Pair := B876 ++ B880
private def B842 : List Pair := B859 ++ B868
private def B791 : List Pair := B825 ++ B842
private def B273 : List Pair := B757 ++ B791
private def B755 : List Pair := [(4, 15)] ++ [(4, 16)]
private def B750 : List Pair := B755 ++ [(5, 6)]
private def B753 : List Pair := [(5, 7)] ++ [(5, 8)]
private def B737 : List Pair := B750 ++ B753
private def B746 : List Pair := [(5, 9)] ++ [(5, 10)]
private def B748 : List Pair := [(5, 11)] ++ [(5, 12)]
private def B742 : List Pair := B746 ++ B748
private def B704 : List Pair := B737 ++ B742
private def B733 : List Pair := [(5, 13)] ++ [(5, 14)]
private def B735 : List Pair := [(5, 15)] ++ [(5, 16)]
private def B721 : List Pair := B733 ++ B735
private def B729 : List Pair := [(6, 7)] ++ [(6, 8)]
private def B731 : List Pair := [(6, 9)] ++ [(6, 10)]
private def B725 : List Pair := B729 ++ B731
private def B713 : List Pair := B721 ++ B725
private def B617 : List Pair := B704 ++ B713
private def B702 : List Pair := [(6, 11)] ++ [(6, 12)]
private def B697 : List Pair := B702 ++ [(6, 13)]
private def B700 : List Pair := [(6, 14)] ++ [(6, 15)]
private def B684 : List Pair := B697 ++ B700
private def B693 : List Pair := [(6, 16)] ++ [(7, 8)]
private def B695 : List Pair := [(7, 9)] ++ [(7, 10)]
private def B689 : List Pair := B693 ++ B695
private def B651 : List Pair := B684 ++ B689
private def B680 : List Pair := [(7, 11)] ++ [(7, 12)]
private def B682 : List Pair := [(7, 13)] ++ [(7, 14)]
private def B668 : List Pair := B680 ++ B682
private def B676 : List Pair := [(7, 15)] ++ [(7, 16)]
private def B678 : List Pair := [(8, 9)] ++ [(8, 10)]
private def B672 : List Pair := B676 ++ B678
private def B660 : List Pair := B668 ++ B672
private def B634 : List Pair := B651 ++ B660
private def B409 : List Pair := B617 ++ B634
private def B615 : List Pair := [(8, 11)] ++ [(8, 12)]
private def B610 : List Pair := B615 ++ [(8, 13)]
private def B613 : List Pair := [(8, 14)] ++ [(8, 15)]
private def B597 : List Pair := B610 ++ B613
private def B606 : List Pair := [(8, 16)] ++ [(9, 10)]
private def B608 : List Pair := [(9, 11)] ++ [(9, 12)]
private def B602 : List Pair := B606 ++ B608
private def B564 : List Pair := B597 ++ B602
private def B593 : List Pair := [(9, 13)] ++ [(9, 14)]
private def B595 : List Pair := [(9, 15)] ++ [(9, 16)]
private def B581 : List Pair := B593 ++ B595
private def B589 : List Pair := [(10, 11)] ++ [(10, 12)]
private def B591 : List Pair := [(10, 13)] ++ [(10, 14)]
private def B585 : List Pair := B589 ++ B591
private def B573 : List Pair := B581 ++ B585
private def B477 : List Pair := B564 ++ B573
private def B562 : List Pair := [(10, 15)] ++ [(10, 16)]
private def B557 : List Pair := B562 ++ [(11, 12)]
private def B560 : List Pair := [(11, 13)] ++ [(11, 14)]
private def B544 : List Pair := B557 ++ B560
private def B553 : List Pair := [(11, 15)] ++ [(11, 16)]
private def B555 : List Pair := [(12, 13)] ++ [(12, 14)]
private def B549 : List Pair := B553 ++ B555
private def B511 : List Pair := B544 ++ B549
private def B540 : List Pair := [(12, 15)] ++ [(12, 16)]
private def B542 : List Pair := [(13, 14)] ++ [(13, 15)]
private def B528 : List Pair := B540 ++ B542
private def B536 : List Pair := [(13, 16)] ++ [(14, 15)]
private def B538 : List Pair := [(14, 16)] ++ [(15, 16)]
private def B532 : List Pair := B536 ++ B538
private def B520 : List Pair := B528 ++ B532
private def B494 : List Pair := B511 ++ B520
private def B443 : List Pair := B477 ++ B494
private def B341 : List Pair := B409 ++ B443
private def B137 : List Pair := B273 ++ B341
private def directLoad (v : Nat) : Wire :=
  (if v < 753 then (if v < 608 then (if v < 549 then (if v < 520 then (if v < 443 then (if v < 341 then (if v < 273 then .load B137 (v - 136) else .load B273 (v - 272)) else (if v < 409 then .load B341 (v - 340) else .load B409 (v - 408))) else (if v < 494 then (if v < 477 then .load B443 (v - 442) else .load B477 (v - 476)) else (if v < 511 then .load B494 (v - 493) else .load B511 (v - 510)))) else (if v < 538 then (if v < 532 then (if v < 528 then .load B520 (v - 519) else .load B528 (v - 527)) else (if v < 536 then .load B532 (v - 531) else .load B536 (v - 535))) else (if v < 542 then (if v < 540 then .load B538 (v - 537) else .load B540 (v - 539)) else (if v < 544 then .load B542 (v - 541) else .load B544 (v - 543))))) else (if v < 581 then (if v < 560 then (if v < 555 then (if v < 553 then .load B549 (v - 548) else .load B553 (v - 552)) else (if v < 557 then .load B555 (v - 554) else .load B557 (v - 556))) else (if v < 564 then (if v < 562 then .load B560 (v - 559) else .load B562 (v - 561)) else (if v < 573 then .load B564 (v - 563) else .load B573 (v - 572)))) else (if v < 593 then (if v < 589 then (if v < 585 then .load B581 (v - 580) else .load B585 (v - 584)) else (if v < 591 then .load B589 (v - 588) else .load B591 (v - 590))) else (if v < 597 then (if v < 595 then .load B593 (v - 592) else .load B595 (v - 594)) else (if v < 602 then .load B597 (v - 596) else (if v < 606 then .load B602 (v - 601) else .load B606 (v - 605))))))) else (if v < 695 then (if v < 668 then (if v < 617 then (if v < 613 then (if v < 610 then .load B608 (v - 607) else .load B610 (v - 609)) else (if v < 615 then .load B613 (v - 612) else .load B615 (v - 614))) else (if v < 651 then (if v < 634 then .load B617 (v - 616) else .load B634 (v - 633)) else (if v < 660 then .load B651 (v - 650) else .load B660 (v - 659)))) else (if v < 680 then (if v < 676 then (if v < 672 then .load B668 (v - 667) else .load B672 (v - 671)) else (if v < 678 then .load B676 (v - 675) else .load B678 (v - 677))) else (if v < 684 then (if v < 682 then .load B680 (v - 679) else .load B682 (v - 681)) else (if v < 689 then .load B684 (v - 683) else (if v < 693 then .load B689 (v - 688) else .load B693 (v - 692)))))) else (if v < 729 then (if v < 704 then (if v < 700 then (if v < 697 then .load B695 (v - 694) else .load B697 (v - 696)) else (if v < 702 then .load B700 (v - 699) else .load B702 (v - 701))) else (if v < 721 then (if v < 713 then .load B704 (v - 703) else .load B713 (v - 712)) else (if v < 725 then .load B721 (v - 720) else .load B725 (v - 724)))) else (if v < 737 then (if v < 733 then (if v < 731 then .load B729 (v - 728) else .load B731 (v - 730)) else (if v < 735 then .load B733 (v - 732) else .load B735 (v - 734))) else (if v < 746 then (if v < 742 then .load B737 (v - 736) else .load B742 (v - 741)) else (if v < 748 then .load B746 (v - 745) else (if v < 750 then .load B748 (v - 747) else .load B750 (v - 749)))))))) else (if v < 961 then (if v < 903 then (if v < 876 then (if v < 825 then (if v < 757 then (if v < 755 then .load B753 (v - 752) else .load B755 (v - 754)) else (if v < 791 then .load B757 (v - 756) else .load B791 (v - 790))) else (if v < 859 then (if v < 842 then .load B825 (v - 824) else .load B842 (v - 841)) else (if v < 868 then .load B859 (v - 858) else .load B868 (v - 867)))) else (if v < 888 then (if v < 884 then (if v < 880 then .load B876 (v - 875) else .load B880 (v - 879)) else (if v < 886 then .load B884 (v - 883) else .load B886 (v - 885))) else (if v < 892 then (if v < 890 then .load B888 (v - 887) else .load B890 (v - 889)) else (if v < 897 then .load B892 (v - 891) else (if v < 901 then .load B897 (v - 896) else .load B901 (v - 900)))))) else (if v < 937 then (if v < 912 then (if v < 908 then (if v < 905 then .load B903 (v - 902) else .load B905 (v - 904)) else (if v < 910 then .load B908 (v - 907) else .load B910 (v - 909))) else (if v < 929 then (if v < 921 then .load B912 (v - 911) else .load B921 (v - 920)) else (if v < 933 then .load B929 (v - 928) else .load B933 (v - 932)))) else (if v < 945 then (if v < 941 then (if v < 939 then .load B937 (v - 936) else .load B939 (v - 938)) else (if v < 943 then .load B941 (v - 940) else .load B943 (v - 942))) else (if v < 954 then (if v < 950 then .load B945 (v - 944) else .load B950 (v - 949)) else (if v < 956 then .load B954 (v - 953) else (if v < 958 then .load B956 (v - 955) else .load B958 (v - 957))))))) else (if v < 1048 then (if v < 1024 then (if v < 999 then (if v < 965 then (if v < 963 then .load B961 (v - 960) else .load B963 (v - 962)) else (if v < 982 then .load B965 (v - 964) else .load B982 (v - 981))) else (if v < 1016 then (if v < 1008 then .load B999 (v - 998) else .load B1008 (v - 1007)) else (if v < 1020 then .load B1016 (v - 1015) else .load B1020 (v - 1019)))) else (if v < 1032 then (if v < 1028 then (if v < 1026 then .load B1024 (v - 1023) else .load B1026 (v - 1025)) else (if v < 1030 then .load B1028 (v - 1027) else .load B1030 (v - 1029))) else (if v < 1041 then (if v < 1037 then .load B1032 (v - 1031) else .load B1037 (v - 1036)) else (if v < 1043 then .load B1041 (v - 1040) else (if v < 1045 then .load B1043 (v - 1042) else .load B1045 (v - 1044)))))) else (if v < 1081 then (if v < 1069 then (if v < 1052 then (if v < 1050 then .load B1048 (v - 1047) else .load B1050 (v - 1049)) else (if v < 1061 then .load B1052 (v - 1051) else .load B1061 (v - 1060))) else (if v < 1077 then (if v < 1073 then .load B1069 (v - 1068) else .load B1073 (v - 1072)) else (if v < 1079 then .load B1077 (v - 1076) else .load B1079 (v - 1078)))) else (if v < 1094 then (if v < 1085 then (if v < 1083 then .load B1081 (v - 1080) else .load B1083 (v - 1082)) else (if v < 1090 then .load B1085 (v - 1084) else .load B1090 (v - 1089))) else (if v < 1098 then (if v < 1096 then .load B1094 (v - 1093) else .load B1096 (v - 1095)) else (if v < 1101 then .load B1098 (v - 1097) else (if v < 1103 then .load B1101 (v - 1100) else .load B1103 (v - 1102)))))))))
private def directPrefix (v : Nat) : Wire :=
  let q := (v - 1105) / 15
  let t := (v - 1105) % 15 + 1
  let p : Pair := (if q < 60 then (if q < 30 then (if q < 15 then (if q < 7 then (if q < 3 then (if q < 1 then (1, 2) else (if q < 2 then (1, 3) else (1, 4))) else (if q < 5 then (if q < 4 then (1, 5) else (1, 6)) else (if q < 6 then (1, 7) else (1, 8)))) else (if q < 11 then (if q < 9 then (if q < 8 then (1, 9) else (1, 10)) else (if q < 10 then (1, 11) else (1, 12))) else (if q < 13 then (if q < 12 then (1, 13) else (1, 14)) else (if q < 14 then (1, 15) else (1, 16))))) else (if q < 22 then (if q < 18 then (if q < 16 then (2, 3) else (if q < 17 then (2, 4) else (2, 5))) else (if q < 20 then (if q < 19 then (2, 6) else (2, 7)) else (if q < 21 then (2, 8) else (2, 9)))) else (if q < 26 then (if q < 24 then (if q < 23 then (2, 10) else (2, 11)) else (if q < 25 then (2, 12) else (2, 13))) else (if q < 28 then (if q < 27 then (2, 14) else (2, 15)) else (if q < 29 then (2, 16) else (3, 4)))))) else (if q < 45 then (if q < 37 then (if q < 33 then (if q < 31 then (3, 5) else (if q < 32 then (3, 6) else (3, 7))) else (if q < 35 then (if q < 34 then (3, 8) else (3, 9)) else (if q < 36 then (3, 10) else (3, 11)))) else (if q < 41 then (if q < 39 then (if q < 38 then (3, 12) else (3, 13)) else (if q < 40 then (3, 14) else (3, 15))) else (if q < 43 then (if q < 42 then (3, 16) else (4, 5)) else (if q < 44 then (4, 6) else (4, 7))))) else (if q < 52 then (if q < 48 then (if q < 46 then (4, 8) else (if q < 47 then (4, 9) else (4, 10))) else (if q < 50 then (if q < 49 then (4, 11) else (4, 12)) else (if q < 51 then (4, 13) else (4, 14)))) else (if q < 56 then (if q < 54 then (if q < 53 then (4, 15) else (4, 16)) else (if q < 55 then (5, 6) else (5, 7))) else (if q < 58 then (if q < 57 then (5, 8) else (5, 9)) else (if q < 59 then (5, 10) else (5, 11))))))) else (if q < 90 then (if q < 75 then (if q < 67 then (if q < 63 then (if q < 61 then (5, 12) else (if q < 62 then (5, 13) else (5, 14))) else (if q < 65 then (if q < 64 then (5, 15) else (5, 16)) else (if q < 66 then (6, 7) else (6, 8)))) else (if q < 71 then (if q < 69 then (if q < 68 then (6, 9) else (6, 10)) else (if q < 70 then (6, 11) else (6, 12))) else (if q < 73 then (if q < 72 then (6, 13) else (6, 14)) else (if q < 74 then (6, 15) else (6, 16))))) else (if q < 82 then (if q < 78 then (if q < 76 then (7, 8) else (if q < 77 then (7, 9) else (7, 10))) else (if q < 80 then (if q < 79 then (7, 11) else (7, 12)) else (if q < 81 then (7, 13) else (7, 14)))) else (if q < 86 then (if q < 84 then (if q < 83 then (7, 15) else (7, 16)) else (if q < 85 then (8, 9) else (8, 10))) else (if q < 88 then (if q < 87 then (8, 11) else (8, 12)) else (if q < 89 then (8, 13) else (8, 14)))))) else (if q < 105 then (if q < 97 then (if q < 93 then (if q < 91 then (8, 15) else (if q < 92 then (8, 16) else (9, 10))) else (if q < 95 then (if q < 94 then (9, 11) else (9, 12)) else (if q < 96 then (9, 13) else (9, 14)))) else (if q < 101 then (if q < 99 then (if q < 98 then (9, 15) else (9, 16)) else (if q < 100 then (10, 11) else (10, 12))) else (if q < 103 then (if q < 102 then (10, 13) else (10, 14)) else (if q < 104 then (10, 15) else (10, 16))))) else (if q < 112 then (if q < 108 then (if q < 106 then (11, 12) else (if q < 107 then (11, 13) else (11, 14))) else (if q < 110 then (if q < 109 then (11, 15) else (11, 16)) else (if q < 111 then (12, 13) else (12, 14)))) else (if q < 116 then (if q < 114 then (if q < 113 then (12, 15) else (12, 16)) else (if q < 115 then (13, 14) else (13, 15))) else (if q < 118 then (if q < 117 then (13, 16) else (14, 15)) else (if q < 119 then (14, 16) else (15, 16))))))))
  let t := if p.1.val ≤ t then t + 1 else t
  .pref p.1 p.2 (if p.2.val ≤ t then t + 1 else t)
def decode (v : Nat) : Wire :=
  if v ≤ 136 then directEdge v else if v ≤ 1104 then directLoad v else directPrefix v
set_option maxHeartbeats 1500000 in
private theorem decode_edge : ∀ a b : V, a ≠ b → decode (eid a b) = edge a b := by
  decide +kernel

private structure Entry where
  row : CNF.Clause Nat
  valid : Base (row.relabel decode)

private def unit : Entry := ⟨[(1,true)],Base.unit 1 (by decide) (by decide)⟩

private def cyc (code : Nat) : Entry :=
  if ok : noDup 5 code then
    let f := fun i : Fin 5 => slot code i.val
    let row := (List.finRange 5).map fun i => (eid (f i) (f (next i)),false)
    ⟨row,by
      have h : Function.Injective f := ok
      have eq : CNF.Clause.relabel decode row = avoid5 f := by
        unfold row CNF.Clause.relabel avoid5
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        rw [decode_edge _ _ (h.ne (next_ne_self (by decide) i).symm)]
      rw [eq]
      exact Base.cycle _ h⟩
  else unit

private def ring (code : Nat) : Entry :=
  if ok : noDup 9 code then
    let f := fun i : Fin 9 => slot code i.val
    let row := chords.map fun p => (eid (f p.1) (f p.2),true)
    ⟨row,by
      have h : Function.Injective f := ok
      have eq : CNF.Clause.relabel decode row = cut f := by
        unfold row CNF.Clause.relabel cut
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        have lt := (of_decide_eq_true (List.mem_filter.mp hp).2).1
        simp only [Function.comp_apply]
        rw [decode_edge _ _ (h.ne (ne_of_lt lt))]
      rw [eq]
      exact Base.ring _ h⟩
  else unit

private def rootCap : Entry :=
  ⟨[(227,false)],Base.bound B137 (by decide +kernel) (by decide +kernel)⟩

/-- Transfer a typed witness to a compact row by exact equality under the
common decoder. A malformed witness cannot add an unproved constraint. -/
private def packRow (row : CNF.Clause Nat) (expected : Clause) (h : Base expected) : Entry :=
  if ok : CNF.Clause.relabel decode row = expected then
    ⟨row,ok.symm ▸ h⟩
  else unit

private def field (v n : Nat) := (v >>> (13*n)) % 8192
private def point (v n : Nat) : V := ⟨field v n % 17,by omega⟩
private def raw (v n : Nat) : Nat × Bool := (field v n / 2,field v n % 2 == 1)
private def block (n : Nat) : List Pair :=
  match decode n with
  | .edge p => [p]
  | .load L _ => L
  | _ => []

private def aux (v : Nat) : Entry :=
  let tag := field v 0
  let row := (List.range (field v 1)).map (fun j => raw v (j+2))
  let a := block (field v 6)
  let b := block (field v 7)
  let p := field v 8
  let q := field v 9
  let i := point v 6
  let j := point v 7
  let k := point v 8
  let u := field v 9
  let pol := field v 10 == 1
  if tag = 2 then
    if hh : 0 < i ∧ i.val ≤ 6 then packRow row _ (.unit i hh.1 hh.2) else unit
  else if tag = 3 then packRow row _ (.left a b p)
  else if tag = 4 then packRow row _ (.right a b q)
  else if tag = 5 then packRow row _ (.both a b p q)
  else if tag = 6 then
    if hh : 0 < i ∧ i < j ∧ k ≠ i ∧ k ≠ j then
      packRow row _ (.lex i j k hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)
    else unit
  else if tag = 7 then
    if hh : Gap i j k u then packRow row _ (.step i j k u pol hh) else unit
  else rootCap

private def unpack (v : Nat) : Entry :=
  if v % 4 = 0 then cyc (v / 4)
  else if v % 4 = 1 then ring (v / 4)
  else aux (v / 4)


private def E0 : List Nat := [
  17178752,17174784,13111552,17043840,16916864,21373056,21369088,13242624,
  21115136,21238144,21111168,25567360,25563392,13373696,25432448,13508736,
  9318528,12873856,29757696,13504768,12742912,29626752,33955968,13639808,
  9449600,12877952,8814720,33952000,13635840,12747008,33821056,13770880,
  9580672,12882048,38146304,13766912,12751104,38015360,13901952,9711744,
  12886144,42340608,13897984,12755200,46538880,14033024,9842816,46534912,
  14029056,12759296,46403968,14164096,9973888,12894336,8831104,50729216,
  14160128,12763392,50598272,14295168,10104960,54923520,14291200,12767488,
  54792576,14426240,10236032,8839296,59117824,14422272,58863872,12771584,
  14557312,10367104,8843392,63312128,14553344,12775680,63181184,14688384,
  10498176,12910720,14684416,12779776,67375488,21500160,17436928,21111296,
  25694464,17568000,17703040,9322624,29888768,17699072,16937216,17834112,
  9453696,17072256,34083072,17830144,16941312,33821184,17965184,9584768,
  17076352,38277376,17961216,16945408,38015488,18096256,9715840,17080448,
  42471680,18092288,16949504,18227328,9846912,46665984,18223360,16953600,
  46404096,18358400,9977984,17088640,18354432,16957696,50598400,18489472]
private def E1 : List Nat := [
  10109056,55054592,18485504,16961792,54792704,18620544,10240128,59248896,
  18616576,16965888,18751616,18747648,18882688,10502272,18878720,16974080,
  25825536,21762304,25432704,21897344,9326720,30019840,21893376,21131520,
  29627008,22028416,34214144,22024448,21135616,33821312,22159488,9588864,
  38408448,22155520,21139712,38015616,22290560,42602752,22286592,21143808,
  42209920,22421632,9851008,46797056,22417664,21147904,46404224,22552704,
  22548736,21152000,50598528,22683776,10113152,55185664,22679808,21156096,
  54792832,22814848,10244224,22810880,58987136,22945920,63574272,22941952,
  21164288,23076992,10506368,23073024,26091648,30150912,26087680,25325824,
  26222720,34345216,26218752,25329920,33821440,26353792,9592960,38539520,
  26349824,25334016,38015744,26484864,42733824,26480896,26615936,46928128,
  26611968,26747008,26743040,25346304,26878080,26874112,25350400,27009152,
  27005184,27140224,27136256,27271296,27267328,30417024,9465984,9339008,
  34476288,30413056,29524224,38674560,30548096,9597056,9343104,38670592,
  30544128,29528320,38015872,30679168,9728128,9347200,42864896,30675200,
  29532416,30810240,9859200,9351296,47059200,30806272,30941312,9990272]
private def E2 : List Nat := [
  9355392,30937344,31072384,10121344,9359488,31068416,31203456,10252416,
  9363584,59642112,31199488,31334528,10383488,9367680,31330560,31465600,
  10514560,9371776,31461632,38805632,34742400,9601152,9474176,38801664,
  34738432,33722624,34873472,9732224,9478272,42995968,34869504,42210304,
  47194240,35004544,9863296,9482368,47190272,35000576,35135616,9994368,
  9486464,35131648,35266688,10125440,9490560,35262720,35397760,10256512,
  9494656,35393792,35528832,10387584,9498752,35524864,35659904,10518656,
  9502848,35655936,39067776,9736320,9609344,39063808,47325312,39198848,
  9867392,9613440,47321344,39194880,39329920,9998464,9617536,39325952,
  39460992,10129536,9621632,39457024,39592064,10260608,9625728,39588096,
  39723136,10391680,9629824,39719168,39854208,10522752,9633920,39850240,
  43393152,9871488,42250368,9744512,43389184,43524224,10002560,42254464,
  9748608,51646720,43520256,42123520,43655296,10133632,9752704,43651328,
  43786368,10264704,9756800,43782400,43917440,10395776,9760896,43913472,
  44048512,10526848,9764992,44044544,47718528,10006656,46448768,9879680,
  47714560,46317824,47849600,10137728,9883776,47845632,47980672,10268800]
private def E3 : List Nat := [
  9887872,47976704,48111744,10399872,9891968,48107776,48242816,10530944,
  9896064,48238848,52043904,10141824,10014848,52039936,50516224,52174976,
  10272896,10018944,52171008,52306048,10403968,10023040,52302080,52437120,
  10535040,10027136,52433152,56369280,10276992,10150016,56365312,56500352,
  10408064,10154112,56631424,10539136,56627456,60694656,10412160,10285184,
  60690688,60825728,10543232,60821760,65020032,10547328,21500288,17707136,
  17199232,13136000,29888896,17699200,29757952,17838208,13648000,17203328,
  13140096,17830272,16941440,33952256,17969280,13779072,17207424,13144192,
  17961344,38146560,18100352,13910144,17211520,13148288,18092416,16949632,
  42340864,18231424,14041216,17215616,13152384,18223488,18362496,14172288,
  17219712,13156480,50860416,18354560,16957824,18493568,14303360,13160576,
  18485632,16961920,18624640,14434432,17227904,13164672,16966016,59118080,
  18755712,14565504,17232000,13168768,16970112,18886784,17236096,13172864,
  16974208,25317760,21901440,21393536,21893504,22032512,13652096,21397632,
  13271168,22024576,21135744,33952384,22163584,13783168,21401728,13275264,
  38408576,22155648,21139840,38146688,22294656,13914240,21405824,13279360]
private def E4 : List Nat := [
  22286720,21143936,42340992,22425728,14045312,21409920,13283456,22417792,
  21148032,22556800,14176384,21414016,13287552,22548864,50483584,50729600,
  22687872,14307456,13291648,22679936,54677888,22818944,14438528,13295744,
  22811008,22950016,14569600,21426304,23081088,14700672,13303936,25587840,
  13398144,26087808,26226816,13656192,25591936,13402240,26218880,25330048,
  26357888,13787264,25596032,13406336,26349952,26488960,25600128,26481024,
  25338240,42341120,26620032,25604224,13414528,26612096,46535424,26751104,
  14180480,25608320,26743168,50475776,26882176,26874240,54670080,27013248,
  27144320,14573696,27275392,27267456,13660288,29786240,13533312,34476416,
  30413184,33952640,33698688,30552192,13791360,29790336,13537408,38670720,
  30544256,29528448,38146944,30683264,13922432,29794432,13541504,30675328,
  29532544,30814336,14053504,47059328,30806400,51261568,30945408,14184576,
  29802624,13549696,30937472,31076480,14315648,13553792,31068544,31207552,
  14446720,13557888,31338624,14577792,31469696,14708864,31461760,38809728,
  13795456,13668480,34738560,33722752,38147072,43004032,34877568,13926528,
  13672576,34869632,35008640,14057600,13676672,35000704,35139712,14188672]
private def E5 : List Nat := [
  13680768,35131776,35270784,14319744,13684864,35401856,14450816,13688960,
  35393920,35532928,14581888,13693056,35664000,14712960,13930624,38183040,
  13803648,39063936,39202944,14061696,13807744,39195008,39334016,14192768,
  13811840,39326080,39465088,14323840,13815936,39457152,39596160,14454912,
  13820032,39727232,14585984,13824128,39858304,14717056,13828224,43397248,
  14065792,13938816,43389312,46535936,43528320,14196864,13942912,43520384,
  43659392,14327936,13947008,43651456,43790464,14459008,13951104,43782528,
  43921536,14590080,13955200,44052608,14721152,44044672,14200960,46579840,
  14073984,47714688,47853696,14332032,14078080,47845760,47984768,14463104,
  14082176,48115840,14594176,14086272,48246912,14725248,14090368,14336128,
  14209152,52179072,14467200,14213248,52171136,52310144,14598272,14217344,
  14729344,14471296,14344320,14602368,14348416,56496512,14733440,14352512,
  14606464,14479488,14737536,14741632,25317888,21127680,21524608,17461376,
  21893632,29889152,22036608,17846400,21528704,17465472,34214400,22024704,
  34083456,22167680,17977472,21532800,17469568,21139968,38277760,22298752,
  18108544,21536896,17473664,42603008,22286848,21144064,42472064,22429824]
private def E6 : List Nat := [
  18239616,21540992,17477760,46797312,22417920,21148160,46666368,22560896,
  18370688,17481856,21152256,50860672,22691968,18501760,21156352,22823040,
  18632832,21553280,21160448,22954112,18763904,21557376,17494144,22942208,
  21164544,63443584,23085184,18894976,23073280,21168640,25718912,26087936,
  25326080,26230912,17596544,26219008,26361984,17600640,26493056,18112640,
  17604736,26481152,25338368,26624128,18243712,25735296,26755200,18374784,
  25739392,26886272,18505856,17617024,26874368,27017344,18636928,17621120,
  27005440,27148416,18768000,17625216,27136512,27279488,18899072,27267584,
  17854592,29917312,17727616,33714688,29524480,30556288,17985664,29921408,
  17731712,38278016,30687360,18116736,29925504,17735808,30818432,18247808,
  29929600,17739904,30949504,18378880,17744000,31080576,18509952,29937792,
  17748096,31211648,18641024,17752192,31342720,18772096,17756288,31473792,
  18903168,38813824,17989760,17862784,38278144,43008128,34881664,18120832,
  17866880,33726976,47202432,35012736,18251904,17870976,35143808,18382976,
  17875072,51384832,35131904,35274880,18514048,17879168,35405952,18645120,
  17883264,35537024,18776192,35668096,18907264,43139200,18124928,17997952]
private def E7 : List Nat := [
  47333504,39207040,18256000,18002048,51527808,39338112,18387072,18006144,
  39326208,39469184,18518144,18010240,39600256,18649216,18014336,39731328,
  18780288,18018432,39862400,18911360,18022528,43401344,18260096,18133120,
  43532416,18391168,18137216,43663488,18522240,18141312,43651584,43794560,
  18653312,18145408,43925632,18784384,18149504,44056704,18915456,18153600,
  18395264,18268288,47857792,18526336,18272384,47988864,18657408,18276480,
  18788480,18280576,48108032,48251008,18919552,18284672,18530432,18403456,
  52183168,18661504,18407552,52171264,18792576,18411648,18923648,18665600,
  18538624,18796672,18542720,18927744,18546816,18800768,18673792,18931840,
  18935936,25849984,21786752,25326208,26235008,25854080,21790848,26219136,
  26366080,22175872,25858176,21794944,26350208,25334400,26497152,22306944,
  25862272,21799040,26481280,25338496,26628224,22438016,25866368,21803136,
  26612352,25342592,26759296,22569088,25870464,21807232,26743424,26890368,
  22700160,25874560,21811328,27021440,22831232,25878656,21815424,27152512,
  22962304,27283584,27267712,34492544,22048896,30048384,21921920,30413440,
  33714816,34214784,33706880,30560384,22179968,30052480,21926016,30544512]
private def E8 : List Nat := [
  38409088,30691456,22311040,30056576,21930112,42865280,30675584,42603392,
  30822528,22442112,30060672,21934208,30806656,30953600,22573184,30064768,
  21938304,30937728,31084672,22704256,30068864,21942400,31215744,22835328,
  30072960,21946496,31346816,22966400,30077056,21950592,31477888,23097472,
  38817920,22184064,22057088,38802048,34738816,38409216,43012224,34885760,
  22315136,22061184,42996352,34869888,35016832,22446208,34254976,22065280,
  47190656,35000960,35147904,22577280,22069376,35132032,35278976,22708352,
  22073472,35263104,35410048,22839424,35541120,22970496,35672192,23101568,
  22319232,22192256,39064192,47337600,39211136,22450304,22196352,51531904,
  39342208,22581376,22200448,39326336,39473280,22712448,22204544,39604352,
  22843520,22208640,39735424,22974592,22212736,39866496,23105664,22216832,
  22454400,22327424,43536512,22585472,22331520,43520640,43667584,22716544,
  22335616,22847616,22339712,43929728,22978688,22343808,44060800,23109760,
  22347904,22589568,22462592,47861888,22720640,22466688,60182656,22851712,
  22470784,22982784,22474880,23113856,22478976,22724736,22597760,52187264,
  22855808,22601856,22986880,22605952,23117952,22859904,22732928,22990976]
private def E9 : List Nat := [
  22737024,23122048,22741120,22995072,22868096,23126144,23130240,34496640,
  30433408,26243200,30179456,26116224,33714944,34345856,33710976,26374272,
  30183552,26120320,30544640,38540160,30695552,26505344,26124416,42734464,
  30826624,26636416,26128512,46928768,30957696,26767488,30195840,26132608,
  51123072,31088768,26898560,26136704,31068928,55317376,31219840,27029632,
  30204032,59511680,31350912,27160704,31481984,27291776,26378368,34377856,
  26251392,34738944,38540288,43016320,34889856,42762368,26509440,26255488,
  34870016,47210624,26640512,34386048,26259584,35152000,26771584,34390144,
  26263680,35283072,26902656,34394240,26267776,35414144,27033728,27164800,
  27295872,26513536,26386560,39215232,26644608,26390656,26775680,26394752,
  39326464,39477376,26906752,26398848,39608448,27037824,26402944,27168896,
  26407040,27299968,26411136,26648704,26521728,26779776,26525824,26910848,
  26529920,27041920,26534016,27172992,26538112,44064896,27304064,26542208,
  26783872,26656896,26914944,26660992,47846144,47997056,27046016,26665088,
  27177088,26669184,27308160,26919040,26792064,52191360,27050112,26796160,
  27181184,26800256,27312256,27054208,26927232,27185280,26931328,27316352]
private def E10 : List Nat := [
  26935424,27189376,27062400,27320448,27324544,30572672,30445696,43020416,
  34893952,30703744,34513024,30449792,42996608,42865664,30834816,34517120,
  30453888,30965888,30457984,31096960,34525312,30462080,31228032,30466176,
  31359104,30470272,31490176,30707840,38707328,30580864,39219328,30838912,
  30584960,51540096,39350400,30969984,30589056,39326592,31101056,30593152,
  39612544,31232128,30597248,31363200,31494272,30605440,30843008,42905728,
  30716032,30974080,30720128,31105152,30724224,31236224,30728320,31367296,
  30732416,31498368,30736512,30978176,30851200,47870080,31109248,30855296,
  48001152,31240320,30859392,31371392,30863488,31502464,31113344,30986368,
  52195456,31244416,30990464,31375488,30994560,31506560,31248512,31379584,
  31125632,31510656,31129728,31383680,31256704,31514752,31518848,34902144,
  34775168,35033216,38842496,34779264,39195648,35164288,38846592,39326720,
  39485568,35295360,34787456,39457792,35426432,38854784,34791552,35557504,
  34795648,39878784,35688576,35037312,43036800,34910336,43548800,35168384,
  34914432,35299456,35430528,43049088,34922624,35561600,43053184,35692672,
  43057280,34930816,51425408,35172480,47235200,35045504,55619712,35303552]
private def E11 : List Nat := [
  47239296,35049600,35434624,35565696,35057792,35696768,35307648,35438720,
  35184768,35569792,35188864,35700864,35442816,35573888,35704960,35324032,
  35577984,35709056,35713152,39231616,39362688,39108736,43521152,39493760,
  43176064,43652224,39624832,39116928,39755904,39886976,51556480,47366272,
  39239808,39497856,39243904,39628928,39248000,39760000,39252096,39891072,
  39501952,39633024,39379072,39764096,39895168,39637120,39510144,39768192,
  39514240,39899264,39772288,39903360,43561088,43434112,43692160,43438208,
  43823232,43954304,44085376,51695744,43569280,43827328,51699840,43958400,
  51703936,44089472,43962496,44093568,43966592,44097664,44101760,47890560,
  48021632,51830912,48152704,48283776,47898752,48156800,47902848,48287872,
  47906944,48160896,48291968,48296064,52355200,52486272,56549504,56680576,
  17707264,17199360,13136128,17838336,17203456,13140224,17834368,17969408,
  17207552,13144320,18100480,17211648,13148416,17215744,13152512,18362624,
  17219840,13156608,14303488,13160704,18624768,14434560,17228032,13164800,
  18620800,18755840,17232128,13168896,17236224,13172992,21901568,21393664,
  22032640,21397760,13271296,22163712,21401856,13275392,21405952,13279488]
private def E12 : List Nat := [
  22425856,21410048,13283584,22556928,21414144,13287680,22552960,22688000,
  13291776,22819072,21422336,13295872,21426432,13299968,13304064,25587968,
  26226944,25592064,13402368,26358016,25596160,13406464,26354048,26489088,
  25600256,13410560,26485120,25604352,13414656,25608448,13418752,25616640,
  13426944,13431040,13435136,13660416,13533440,13791488,29790464,13537536,
  30548352,13922560,29794560,13541632,14053632,14184704,29802752,13549824,
  14315776,29806848,13553920,14446848,29810944,13558016,31203712,14577920,
  13562112,14708992,29819136,13566208,13795584,33984768,13668608,13926656,
  13672704,14057728,13676800,14188800,13680896,14319872,13684992,14450944,
  13689088,14582016,13693184,14713088,13697280,42373376,13930752,13803776,
  14061824,13807872,14192896,13811968,14323968,13816064,14455040,13820160,
  14586112,13824256,14717184,13828352,43397376,14065920,13938944,14196992,
  13943040,14328064,13947136,14459136,13951232,14590208,13955328,14721280,
  13959424,14201088,46579968,14074112,14332160,14078208,47849856,14463232,
  14082304,14594304,14086400,14725376,14090496,14336256,14209280,14467328,
  14213376,14598400,14217472,14729472,14221568,14471424,14344448,14602496]
private def E13 : List Nat := [
  14348544,14733568,14352640,14606592,14479616,14737664,14483712,14741760,
  14614784,21524736,17461504,21528832,21532928,17469696,21537024,17473792,
  21541120,17477888,21545216,17481984,21549312,17486080,21553408,21557504,
  17494272,21561600,17498368,25719040,25723136,17596672,25727232,17600768,
  25731328,25735424,17608960,25739520,17613056,25743616,17617152,25747712,
  25751808,17625344,27279616,17629440,17854720,17727744,17985792,17731840,
  18116864,17735936,18247936,29929728,17740032,18379008,29933824,17744128,
  18510080,17748224,18641152,29942016,17752320,31342848,18772224,17756416,
  18903296,17760512,17989888,34115840,17862912,18120960,34119936,17867008,
  18252032,34124032,17871104,18383104,34128128,17875200,18514176,34132224,
  17879296,18645248,17883392,18776320,34140416,18907392,17891584,18125056,
  17998080,18256128,18002176,18387200,18006272,18518272,18010368,18649344,
  18014464,18780416,18018560,18911488,18260224,18133248,18391296,18137344,
  18522368,18141440,18653440,18145536,18784512,18149632,18915584,18153728,
  18395392,18268416,18526464,18272512,18657536,18276608,18788608,18280704,
  18919680,18284800,18530560,18403584,18661632,18407680,18792704,18411776]
private def E14 : List Nat := [
  18923776,18415872,18665728,18538752,18796800,18542848,18927872,18546944,
  18800896,18673920,18931968,18678016,18936064,18809088,25850112,25854208,
  21790976,25858304,21795072,25862400,21799168,25866496,21803264,25870592,
  21807360,25874688,21811456,21815552,25882880,21819648,25886976,21823744,
  22049024,30048512,21922048,22180096,30052608,21926144,22311168,30056704,
  21930240,22442240,30060800,21934336,22573312,30064896,21938432,22704384,
  30068992,21942528,22835456,30073088,21946624,22966528,21950720,23097600,
  21954816,22184192,22057216,22315264,22061312,22446336,34255104,22065408,
  22577408,22069504,22708480,22073600,22839552,22077696,22970624,23101696,
  22319360,22192384,22450432,38449408,22196480,22581504,22200576,22712576,
  22204672,22843648,22208768,22974720,22212864,23105792,22216960,22454528,
  22327552,22585600,22331648,22716672,22335744,22847744,22339840,22978816,
  22343936,23109888,22348032,22589696,22462720,22720768,22466816,22851840,
  22470912,22982912,22475008,23113984,22479104,22724864,22597888,22855936,
  22601984,22987008,22606080,23118080,22610176,22860032,22733056,22991104,
  22737152,23122176,22741248,22995200,22868224,23126272,22872320,23130368]
private def E15 : List Nat := [
  26243328,26116352,26374400,30183680,26120448,26505472,26124544,26636544,
  26128640,26767616,30195968,26132736,26898688,30200064,26136832,27029760,
  30204160,26140928,27160832,30208256,26145024,27291904,30212352,26149120,
  26378496,34377984,26251520,26509568,34382080,26255616,26640640,26259712,
  26771712,34390272,26263808,26902784,26267904,27033856,27164928,34402560,
  26276096,27296000,34406656,26280192,26513664,26386688,26644736,26390784,
  26775808,26394880,26906880,26398976,27037952,26403072,27169024,27300096,
  26648832,26521856,26779904,26525952,26910976,26530048,27042048,26534144,
  27173120,26538240,27304192,26542336,26784000,26657024,26915072,26661120,
  27046144,26665216,27177216,26669312,27308288,26673408,26919168,26792192,
  27050240,26796288,27181312,26800384,27312384,26804480,27054336,26927360,
  27185408,26931456,27316480,26935552,27189504,27062528,27320576,27066624,
  27324672,30572800,34509056,30445824,30703872,34513152,30449920,30834944,
  30454016,30966016,34521344,30458112,31097088,34525440,31228160,31359232,
  30470400,31490304,30707968,38707456,30580992,30839040,38711552,30585088,
  51540224,30970112,30589184,31101184,38719744,30593280,31232256,30597376]
private def E16 : List Nat := [
  31363328,31494400,38732032,30843136,30716160,30974208,30720256,31105280,
  30724352,31236352,30728448,31367424,30732544,31498496,30978304,30851328,
  31109376,30855424,31240448,30859520,31371520,30863616,31502592,31113472,
  30986496,31244544,30990592,31375616,30994688,31506688,30998784,31248640,
  31121664,31379712,31125760,31510784,31129856,31383808,31256832,31514880,
  31260928,31518976,43028736,34902272,38838528,34775296,35033344,38842624,
  34779392,35164416,38846720,34783488,39330816,39485696,35295488,38850816,
  34787584,35426560,38854912,34791680,35557632,38859008,35688704,35037440,
  34910464,43548928,35168512,34914560,35299584,43045120,34918656,35430656,
  43049216,34922752,35561728,43053312,34926848,35692800,43057408,34930944,
  51425536,35172608,47235328,35045632,55619840,35303680,47239424,35049728,
  35434752,35053824,35565824,47247616,35057920,35696896,35062016,35307776,
  35438848,35184896,35569920,35188992,35700992,35193088,35442944,35574016,
  35320064,35705088,35324160,35578112,35709184,35455232,35713280,47358208,
  39231744,43168000,39104768,39362816,39108864,39493888,43176192,39112960,
  39624960,39117056,39756032,43184384,39121152,39887104,51556608,39366912]
private def E17 : List Nat := [
  47366400,39239936,39497984,47370496,39244032,39629056,47374592,39760128,
  39252224,39891200,39502080,39633152,39379200,39764224,51572992,39895296,
  51577088,39637248,39510272,39768320,39899392,39772416,39903488,43561216,
  43434240,43692288,43438336,43823360,43954432,44085504,43696384,51695872,
  43569408,43827456,51699968,51708160,43831552,44093696,43839744,44097792,
  43974912,48021760,51831040,47767808,48152832,48283904,47898880,48156928,
  47902976,48288000,47907072,48292096,52232448,25837952,21774720,25710976,
  21520768,25833984,21770752,25580032,21389824,25703040,25576064,30032256,
  21905792,17715584,21524864,17461632,30028288,21901824,29774336,21393920,
  29897344,29770368,34226560,22036864,17846656,21528960,17465728,34222592,
  22032896,33968640,21398016,34091648,33964672,22167936,17977728,21533056,
  17469824,38416896,22163968,38162944,21402112,38285952,38158976,22299008,
  18108800,21537152,17473920,42611200,22295040,21406208,42480256,22430080,
  18239872,21541248,17478016,46805504,22426112,21410304,46674560,22561152,
  18370944,21545344,17482112,50999808,22557184,50745856,21414400,50868864,
  22692224,18502016,21549440,17486208,55194112,22688256,21418496,55063168]
private def E18 : List Nat := [
  22823296,18633088,21553536,17490304,22819328,21422592,59257472,22954368,
  18764160,21557632,17494400,63582720,22950400,21426688,63451776,23085440,
  18895232,21561728,17498496,23081472,21430784,26100096,17719680,25719168,
  30159360,26096128,29778432,25588224,29897472,34357632,26231168,17850752,
  25723264,17596800,34353664,26227200,33972736,25592320,34091776,33964800,
  26362240,17981824,25727360,17600896,38547968,26358272,25596416,38286080,
  26493312,18112896,25731456,17604992,42742272,26489344,25600512,42480384,
  26624384,18243968,25735552,17609088,46936576,26620416,25604608,46674688,
  26755456,18375040,25739648,17613184,26751488,25608704,26886528,18506112,
  25743744,55325184,26882560,27017600,18637184,25747840,17621376,27013632,
  25616896,27148672,18768256,25751936,17625472,27144704,25620992,27279744,
  18899328,25756032,17629568,27275776,30425472,17854848,29917568,17727872,
  34484736,30421504,33976832,29786624,34091904,38683008,30556544,17985920,
  29921664,17731968,38679040,30552576,29790720,38286208,30687616,18116992,
  29925760,17736064,42873344,30683648,29794816,42480512,30818688,18248064,
  29929856,17740160,47067648,30814720,29798912,46674816,30949760,18379136]
private def E19 : List Nat := [
  29933952,17744256,51261952,30945792,29803008,50869120,31080832,18510208,
  29938048,17748352,55456256,31076864,29807104,55063424,31211904,18641280,
  29942144,17752448,31207936,29811200,31342976,18772352,29946240,17756544,
  31339008,31474048,31470080,38814080,34750848,17990016,17863040,38810112,
  34746880,33985024,38286336,43008384,34881920,18121088,34120064,17867136,
  34877952,33989120,47202688,35012992,18252160,34124160,17871232,47198720,
  35009024,33993216,35144064,18383232,34128256,17875328,35140096,35275136,
  18514304,34132352,17879424,35271168,34001408,35406208,18645376,17883520,
  35402240,34005504,35537280,18776448,34140544,17887616,35533312,34009600,
  35668352,18907520,17891712,35664384,39076224,18125184,38314368,17998208,
  39072256,38183424,47333760,39207296,18256256,18002304,39203328,51528064,
  39338368,18387328,18006400,39334400,39469440,18518400,18010496,39465472,
  39600512,18649472,18014592,39596544,39731584,18780544,18018688,39727616,
  39862656,18911616,18022784,39858688,43401600,18260352,18133376,43397632,
  42381824,43532672,18391424,18137472,43528704,43663744,18522496,18141568,
  43659776,42390016,43794816,18653568,42525056,18145664,43790848,42394112]
private def E20 : List Nat := [
  43925888,18784640,18149760,43921920,44056960,18915712,18153856,44052992,
  18395520,18268544,47723008,46580224,47858048,18526592,18272640,47854080,
  47989120,18657664,18276736,47985152,46588416,48120192,18788736,18280832,
  48116224,48251264,18919808,48247296,52052352,18530688,18403712,52048384,
  52183424,18661760,18407808,52179456,52314496,18792832,18411904,52310528,
  52445568,18923904,18416000,18665856,18538880,56508800,18796928,18542976,
  56504832,56639872,18928000,18547072,60703104,18801024,18674048,60699136,
  60834176,18932096,18678144,18936192,18809216,30167424,26104192,30040448,
  25850240,21787008,30159488,26096256,29778560,25588352,30028544,34361728,
  26235264,22045056,25854336,21791104,34353792,26227328,33972864,25592448,
  34222848,26366336,22176128,25858432,21795200,38548096,26358400,25596544,
  38417152,26497408,22307200,25862528,21799296,42742400,26489472,25600640,
  42611456,26628480,22438272,25866624,21803392,46936704,26620544,25604736,
  46805760,26759552,22569344,25870720,21807488,51131008,26751616,25608832,
  51000064,26890624,22700416,25874816,25612928,27021696,22831488,25878912,
  21815680,27013760,25617024,27152768,22962560,25883008,21819776,27144832]
private def E21 : List Nat := [
  25621120,63582976,27283840,27275904,25625216,34492800,22049152,30048640,
  21922176,34484864,30421632,33976960,29786752,34222976,38687104,30560640,
  22180224,30052736,21926272,38679168,30552704,38171264,29790848,38417280,
  30691712,22311296,30056832,21930368,30683776,29794944,30822784,22442368,
  30060928,21934464,30814848,46805888,30953856,22573440,30065024,21938560,
  30945920,29803136,31084928,22704512,30069120,21942656,31076992,29807232,
  31216000,22835584,30073216,21946752,31208064,29811328,31347072,22966656,
  30077312,21950848,31339136,29815424,31478144,23097728,30081408,21954944,
  31470208,29819520,22184320,22057344,34747008,38175360,33985152,38417408,
  43012480,34886016,22315392,22061440,34878080,33989248,47206784,35017088,
  22446464,34255232,22065536,35009152,33993344,35148160,22577536,34259328,
  22069632,35140224,35279232,22708608,34263424,22073728,35271296,34001536,
  35410304,22839680,34267520,22077824,35402368,34005632,35541376,22970752,
  34271616,22081920,35533440,34009728,35672448,23101824,35664512,22319488,
  22192512,39072384,42611840,47337856,39211392,22450560,22196608,39203456,
  51532160,39342464,22581632,22200704,51524224,39334528,39473536,22712704]
private def E22 : List Nat := [
  38457728,22204800,39465600,38195840,39604608,22843776,22208896,39596672,
  39735680,22974848,22212992,39727744,39866752,23105920,22217088,39858816,
  43405696,22454656,22327680,42381952,43536768,22585728,22331776,43528832,
  43667840,22716800,22335872,43659904,43798912,22847872,22339968,43790976,
  43929984,22978944,22344064,43922048,44061056,23110016,22589824,22462848,
  46580352,47862144,22720896,22466944,47854208,46584448,47993216,22851968,
  22471040,47985280,48124288,22983040,22475136,48116352,48255360,23114112,
  22479232,22724992,22598016,52187520,22856064,22602112,60306048,52179584,
  52318592,22987136,22606208,52449664,23118208,22610304,22860160,22733184,
  56512896,22991232,22737280,56643968,23122304,22741376,22995328,22868352,
  60838272,23126400,22872448,23130496,23003520,26243456,30179712,26116480,
  34484992,30421760,33977088,29786880,34354048,33973120,38691200,30564736,
  26374528,30183808,26120576,38679296,30552832,29790976,38548352,30695808,
  26505600,30187904,26124672,42873600,30683904,42742656,30826880,26636672,
  30192000,26128768,47067904,30814976,29799168,46936960,30957952,26767744,
  30196096,26132864,30946048,29803264,51131264,31089024,26898816,30200192]
private def E23 : List Nat := [
  26136960,31077120,29807360,55325568,31220096,27029888,30204288,26141056,
  31208192,29811456,31351168,27160960,30208384,26145152,63845120,31339264,
  63714176,31482240,27292032,30212480,26149248,38822272,34759040,26378624,
  34378112,26251648,34747136,38175488,33985280,38548480,43016576,34890112,
  26509696,34382208,26255744,43004672,34878208,42742784,47210880,35021184,
  26640768,34386304,26259840,33993472,51405184,35152256,26771840,34390400,
  26263936,35140352,35283328,26902912,34394496,26268032,35271424,35414400,
  27033984,34398592,26272128,35402496,34005760,35545472,27165056,34402688,
  26276224,35533568,34009856,35676544,27296128,34406784,26280320,26513792,
  26386816,47341952,39215488,26644864,38580608,26390912,47330048,38187776,
  51536256,39346560,26775936,26395008,39477632,26907008,26399104,39608704,
  27038080,38592896,26403200,39596800,27169152,26407296,39870848,27300224,
  26411392,26648960,26521984,51667328,43540864,26780032,26526080,43528960,
  43671936,26911104,26530176,43660032,43803008,27042176,26534272,43934080,
  27173248,26538368,44065152,27304320,26784128,26657152,47866240,26915200,
  26661248,47854336,46584576,47997312,27046272,26665344,47985408,46588672]
private def E24 : List Nat := [
  27177344,26669440,48259456,27308416,26673536,26919296,51171712,26792320,
  52191616,27050368,26796416,27181440,26800512,27312512,26804608,27054464,
  26927488,27185536,26931584,27316608,26935680,27189632,27062656,27320704,
  27066752,27324800,30572928,30445952,38810496,34747264,38175616,33985408,
  38679552,43020672,34894208,30704000,30450048,43004800,34878336,42873856,
  47214976,35025280,30835072,30454144,47199104,35009408,35156352,30966144,
  34521472,30458240,35140480,33997696,35287424,31097216,34525568,30462336,
  35418496,31228288,30466432,35402624,34005888,31359360,34533760,30470528,
  35533696,34009984,35680640,31490432,34014080,30708096,38707584,30581120,
  42873984,47346048,39219584,30839168,38711680,30585216,39203712,51540352,
  39350656,30970240,38715776,30589312,39334784,39481728,31101312,38719872,
  30593408,31232384,38723968,30597504,39596928,31363456,31494528,30605696,
  30843264,30716288,43544960,30974336,30720384,43529088,31105408,30724480,
  31236480,30728576,31367552,30732672,31498624,30978432,30851456,47870336,
  31109504,30855552,47854464,48001408,31240576,30859648,31371648,30863744,
  31502720,31113600,30986624,52195712,31244672,30990720,52179840,31375744]
private def E25 : List Nat := [
  30994816,31506816,30998912,31248768,31121792,31379840,31125888,31510912,
  31129984,31383936,31256960,31515008,31261056,31519104,31392128,43155840,
  43028864,34902400,38838656,39223680,35033472,38842752,34779520,47330304,
  39203840,38188032,39354752,35164544,38846848,39334912,39485824,35295616,
  34787712,39465984,38196224,35426688,38855040,34791808,59913216,39747968,
  35557760,34795904,39879040,35688832,34800000,39859200,35037568,43037056,
  34910592,51675520,43549056,35168640,34914688,35299712,43045248,34918784,
  60064128,35430784,43049344,34922880,35561856,43053440,34926976,35692928,
  43057536,34931072,51425664,35172736,47235456,35045760,55619968,35303808,
  47239552,35049856,55981056,35434880,35053952,35565952,47247744,35697024,
  35307904,51433856,60326272,35438976,35185024,35570048,35189120,35701120,
  35193216,35443072,35316096,35574144,35320192,35705216,35324288,35578240,
  35451264,35709312,35455360,35713408,47358336,43168128,39104896,43553152,
  39362944,43172224,39108992,43529344,39494016,43176320,39113088,39625088,
  43180416,39117184,43184512,39121280,43188608,39125376,51556736,39367040,
  39498112,47370624,39244160,47854720,39629184,47374720,39248256,39891328]
private def E26 : List Nat := [
  47382912,39256448,39502208,39375232,39633280,39379328,39764352,39895424,
  51577216,39637376,39768448,39514496,39899520,39518592,39772544,39903616,
  43438464,47505792,43442560,47509888,43696512,51696000,43827584,51700096,
  43573632,43831680,43966848,44097920,51835264,47772032,47776128,47899008,
  56029568,47903104,47907200,30167552,26104320,21914112,25850368,21787136,
  30163584,26100352,29909632,25719424,30032640,29905664,34361856,26235392,
  34234880,22045184,25854464,21791232,34357888,26231424,34103936,25723520,
  34226944,34099968,38556160,26366464,38429184,22176256,25858560,21795328,
  38552192,26362496,38298240,25727616,38421248,38294272,42750464,26497536,
  42623488,22307328,25862656,21799424,42746496,26493568,42492544,25731712,
  42615552,26628608,22438400,25866752,21803520,46940800,26624640,46686848,
  25735808,46809856,46682880,26759680,22569472,25870848,21807616,51135104,
  26755712,25739904,51004160,26890752,22700544,25874944,21811712,55329408,
  26886784,55075456,25744000,55198464,27021824,22831616,25879040,21815808,
  59523712,27017856,25748096,59392768,27152896,22962688,25883136,21819904,
  63718016,27148928,25752192,63587072,27283968,23093760,25887232,21824000]
private def E27 : List Nat := [
  67912320,27280000,25756288,67781376,34492928,30429696,22049280,30048768,
  21922304,30425728,34108032,29917824,34227072,34100096,38687232,30560768,
  38433280,22180352,30052864,21926400,38683264,30556800,29921920,38421376,
  30691840,22311424,30056960,21930496,42877568,30687872,29926016,42615680,
  30822912,22442496,30061056,21934592,47071872,30818944,29930112,46809984,
  30953984,22573568,30065152,21938688,30950016,29934208,51004288,31085056,
  22704640,30069248,21942784,31081088,29938304,31216128,22835712,30073344,
  21946880,31212160,29942400,31347200,22966784,30077440,21950976,31343232,
  29946496,63587200,31478272,23097856,30081536,21955072,31474304,34755072,
  22184448,22057472,38814336,34751104,38306432,34116224,38421504,38294528,
  43012608,34886144,22315520,34251264,22061568,43008640,34882176,42500736,
  34120320,42615808,47206912,35017216,22446592,22065664,47202944,35013248,
  34124416,46810112,35148288,22577664,34259456,22069760,35144320,50889344,
  34128512,51004416,35279360,22708736,34263552,22073856,35275392,34132608,
  35410432,22839808,34267648,22077952,35406464,34136704,35541504,22970880,
  34271744,22082048,35537536,34140800,35672576,23101952,34275840,35668608]
private def E28 : List Nat := [
  39080448,22319616,38445568,22192640,43139712,39076480,38314624,42615936,
  47337984,39211520,22450688,38449664,22196736,47334016,39207552,38318720,
  46810240,51532288,39342592,22581760,38453760,22200832,39338624,38322816,
  39473664,22712832,38457856,22204928,39469696,38326912,39604736,22843904,
  38461952,22209024,39600768,38331008,39735808,22974976,22213120,39731840,
  39866880,23106048,38470144,22217216,39862912,43405824,22454784,22327808,
  43401856,43536896,22585856,22331904,51659392,43532928,43667968,22716928,
  22336000,43664000,43799040,22848000,22340096,43795072,42525312,43930112,
  22979072,22344192,43926144,44061184,23110144,22348288,44057216,47731200,
  22589952,22462976,47727232,47862272,22721024,22467072,47858304,47993344,
  22852096,22471168,47989376,48124416,22983168,22475264,48120448,48255488,
  23114240,22479360,48251520,52056576,22725120,22598144,52052608,52187648,
  22856192,22602240,60310144,52183680,50913920,52318720,22987264,22606336,
  52314752,52449792,23118336,22610432,22860288,22733312,56513024,22991360,
  22737408,56509056,56644096,23122432,22741504,60707328,22995456,22868480,
  60703360,23126528,22872576,23130624,23003648,30433792,34370048,26243584]
private def E29 : List Nat := [
  30179840,26116608,34489088,30425856,34108160,29917952,34358144,34104192,
  30564864,26374656,30183936,26120704,38683392,30556928,38302464,29922048,
  38552448,30695936,26505728,30188032,26124800,42877696,30688000,42496768,
  29926144,42746752,30827008,26636800,30192128,26128896,47072000,30819072,
  29930240,46941056,30958080,26767872,30196224,26132992,51266304,30950144,
  29934336,31089152,26898944,30200320,26137088,55460608,31081216,29938432,
  55329664,31220224,27030016,30204416,26141184,59654912,31212288,29942528,
  59523968,31351296,27161088,30208512,26145280,63849216,31343360,29946624,
  31482368,27292160,30212608,26149376,31474432,38822400,34759168,38568448,
  26378752,34378240,26251776,38814464,34751232,38306560,34116352,38552576,
  38298624,43016704,34890240,26509824,34382336,26255872,43008768,34882304,
  42500864,34120448,42746880,42492928,47211008,35021312,26640896,34386432,
  26259968,47203072,35013376,34124544,46941184,35152384,26771968,34390528,
  26264064,51397376,35144448,34128640,51135488,35283456,26903040,34394624,
  26268160,55591680,35275520,34132736,35414528,27034112,34398720,26272256,
  35406592,34136832,35545600,27165184,34402816,26276352,35537664,34140928]
private def E30 : List Nat := [
  35676672,27296256,34406912,26280448,35668736,34145024,43147776,26513920,
  38576640,26386944,43139840,39076608,38314752,42747008,47342080,39215616,
  26644992,38580736,26391040,47334144,39207680,46941312,51536384,39346688,
  26776064,38584832,26395136,51528448,39338752,38322944,39477760,26907136,
  38588928,26399232,39469824,39608832,27038208,38593024,26403328,39600896,
  38331136,39739904,27169280,26407424,39731968,39870976,27300352,26411520,
  39863040,26649088,26522112,43401984,46703360,43540992,26780160,26526208,
  43533056,43672064,26911232,42783232,26530304,43664128,43803136,27042304,
  26534400,43795200,43934208,27173376,26538496,43926272,44065280,27304448,
  26542592,44057344,26784256,26657280,47866368,26915328,26661376,47858432,
  47997440,27046400,26665472,47989504,48128512,27177472,26669568,48120576,
  48259584,27308544,26673664,48251648,26919424,26792448,52191744,27050496,
  26796544,52183808,52322816,27181568,26800640,52453888,27312640,26804736,
  52445952,27054592,26927616,27185664,26931712,56648192,27316736,26935808,
  56640256,27189760,27062784,60842496,27320832,27066880,60834560,27324928,
  27197952,38826496,34763264,38699520,30573056,34509312,30446080,38814592]
private def E31 : List Nat := [
  34751360,38306688,34116480,38683648,38302720,43020800,34894336,30704128,
  34513408,30450176,43008896,34882432,42500992,34120576,42877952,47215104,
  35025408,30835200,34517504,30454272,47203200,35013504,34124672,47072256,
  35156480,30966272,34521600,30458368,35144576,34128768,35287552,31097344,
  34525696,30462464,55591808,35275648,34132864,55460864,35418624,31228416,
  34529792,30466560,59786112,35406720,34136960,35549696,31359488,34533888,
  30470656,63980416,35537792,34141056,63849472,35680768,31490560,30474752,
  35668864,30708224,38707712,30581248,43139968,39076736,42505088,38314880,
  42878080,47346176,39219712,30839296,38711808,30585344,39207808,38318976,
  51540480,39350784,30970368,38715904,30589440,39338880,38323072,39481856,
  31101440,38720000,30593536,39469952,38327168,39612928,31232512,38724096,
  30597632,39601024,38331264,39744000,31363584,38728192,30601728,39732096,
  39875072,31494656,38732288,30605824,47477248,30843392,42906112,30716416,
  43545088,30974464,30720512,51266816,43676160,31105536,30724608,43664256,
  43807232,31236608,30728704,43795328,43938304,31367680,30732800,44069376,
  31498752,30736896,30978560,30851584,47870464,31109632,30855680,47858560]
private def E32 : List Nat := [
  48001536,31240704,30859776,47989632,48132608,31371776,30863872,48263680,
  31502848,31113728,30986752,60322304,52195840,31244800,30990848,31375872,
  30994944,31506944,30999040,52446080,31248896,31121920,31379968,31126016,
  56652288,31511040,31130112,31384064,31257088,31515136,31261184,31519232,
  31392256,43155968,43028992,34902528,38838784,34775552,43140096,39076864,
  42505216,38315008,43009152,42501248,39223808,35033600,38842880,34779648,
  47334400,39207936,38319104,47203456,51544576,39354880,35164672,38846976,
  34783744,51528704,39339008,38323200,51397760,39485952,35295744,38851072,
  34787840,39470080,38327296,39617024,35426816,38855168,34791936,39601152,
  38331392,39748096,35557888,38859264,34796032,39732224,39879168,35688960,
  38863360,34800128,39863296,35037696,43037184,34910720,51675648,43549184,
  35168768,43041280,34914816,43533312,43680256,35299840,43045376,34918912,
  43664384,35430912,43049472,34923008,43942400,35561984,43053568,34927104,
  35693056,43057664,34931200,51425792,35172864,47235584,35045888,47874560,
  55620096,35303936,47239680,35049984,47858688,35435008,35054080,35566080,
  47247872,35058176,35697152,35062272,35308032,35181056,60326400,52199936]
private def E33 : List Nat := [
  35439104,35185152,35570176,35189248,35701248,35193344,35443200,35316224,
  35574272,35320320,35705344,35578368,35709440,35455488,35713536,35586560,
  47358464,39232000,43168256,39105024,43402368,43553280,39363072,43172352,
  39109120,42517632,51528960,43684352,43176448,39113216,39625216,43180544,
  39117312,39756288,43184640,39121408,39887360,43188736,39125504,51556864,
  39367168,39240192,46711936,39498240,47370752,39244288,47858816,39629312,
  47374848,39248384,39760384,39252480,39891456,47383040,39256576,39502336,
  51565056,39375360,39633408,51569152,39379456,52184192,39764480,39383552,
  39895552,39637504,39510528,39768576,39514624,39899648,39772672,39645696,
  39903744,39907840,39780864,43434496,43692544,43438592,47858944,43823616,
  43442688,43446784,51696128,60334592,43827712,51700224,51704320,51708416,
  43581952,43831808,43704832,43708928,44098048,44102144,47763968,47899136,
  56029696,47903232,48288256,56033792,47907328,60359168,52232704,34497152,
  30433920,34370176,26243712,30179968,26116736,34493184,30429952,34239232,
  30049024,34362240,34235264,38691456,30564992,26374784,30184064,26120832,
  38687488,30561024,38433536,30053120,38556544,38429568,30696064,26505856]
private def E34 : List Nat := [
  30188160,26124928,42881792,30692096,30057216,42750848,42623872,30827136,
  26636928,30192256,26129024,47076096,30823168,30061312,46945152,46818176,
  30958208,26768000,30196352,26133120,51270400,30954240,30065408,51139456,
  31089280,26899072,30200448,26137216,55464704,31085312,55210752,30069504,
  55333760,31220352,27030144,30204544,26141312,59659008,31216384,59405056,
  30073600,59528064,31351424,27161216,30208640,26145408,31347456,30077696,
  31482496,27292288,30212736,26149504,31478528,30081792,38822528,34759296,
  38568576,26378880,34378368,26251904,38818560,34755328,38437632,34247424,
  38556672,43016832,34890368,26509952,34382464,26256000,34886400,42631936,
  34251520,42750976,42624000,47211136,35021440,26641024,34386560,26260096,
  47207168,35017472,34255616,46945280,51405440,35152512,26772096,34390656,
  26264192,35148544,34259712,51139584,35283584,26903168,34394752,26268288,
  55595776,35279616,34263808,55333888,35414656,27034240,34398848,26272384,
  35410688,34267904,59528192,35545728,27165312,34402944,26276480,35541760,
  34272000,35676800,27296384,34407040,26280576,35672832,43147904,39084672,
  26514048,38576768,26387072,43143936,39080704,42636032,38445824,42751104]
private def E35 : List Nat := [
  47342208,39215744,26645120,38580864,26391168,47338240,39211776,38449920,
  46945408,51536512,39346816,26776192,38584960,26395264,51532544,39342848,
  38454016,39477888,26907264,26399360,55726848,39473920,39608960,27038336,
  26403456,39604992,39740032,27169408,38597248,26407552,39736064,39871104,
  27300480,26411648,39867136,38470400,43410048,26649216,26522240,47469312,
  43406080,42644224,46818560,51667584,43541120,26780288,26526336,51663616,
  43537152,43672192,26911360,42783360,26530432,43668224,42652416,43803264,
  27042432,26534528,60052224,43799296,59528448,43934336,27173504,26538624,
  43930368,44065408,27304576,26542720,44061440,47735424,26784384,26657408,
  51794688,47731456,47866496,26915456,26661504,47862528,47997568,27046528,
  26665600,47993600,48128640,27177600,26669696,48124672,48259712,27308672,
  26673792,48255744,52060800,26919552,26792576,52056832,52191872,27050624,
  26796672,52187904,27181696,26800768,52318976,52454016,27312768,26804864,
  52450048,27054720,26927744,27185792,26931840,56513280,27316864,26935936,
  27189888,27062912,27320960,27067008,27325056,27198080,38826624,38699648,
  30573184,34509440,30446208,38818688,34755456,38437760,34247552,38687744]
private def E36 : List Nat := [
  43020928,34894464,30704256,34513536,30450304,43012992,34886528,42632064,
  34251648,42882048,35025536,30835328,34517632,30454400,47207296,35017600,
  47076352,35156608,30966400,34521728,30458496,51401600,35148672,34259840,
  51270656,35287680,31097472,34525824,30462592,55595904,35279744,34263936,
  55464960,35418752,31228544,34529920,30466688,59790208,35410816,34268032,
  59659264,35549824,31359616,34534016,30470784,63984512,35541888,34272128,
  63853568,35680896,31490688,34538112,30474880,35672960,34276224,30708352,
  38707840,30581376,43144064,39080832,42636160,38445952,42882176,42628224,
  47346304,39219840,30839424,38711936,30585472,47338368,39211904,47076480,
  51540608,39350912,30970496,38716032,30589568,39342976,51024768,39481984,
  31101568,38720128,30593664,55726976,39474048,38458240,39613056,31232640,
  38724224,30597760,39605120,38462336,59659392,39744128,31363712,38728320,
  30601856,39736192,38466432,39875200,31494784,38732416,30605952,39867264,
  43414144,30843520,30716544,43406208,43545216,30974592,30720640,43537280,
  51028864,43676288,31105664,30724736,43668352,43807360,31236736,30728832,
  43799424,43938432,31367808,42922624,30732928,43930496,44069504,31498880]
private def E37 : List Nat := [
  30737024,30978688,30851712,51794816,51032960,47870592,31109760,30855808,
  47862656,48001664,31240832,30859904,47993728,31371904,30864000,48124800,
  48263808,31502976,30868096,48255872,31113856,30986880,52195968,31244928,
  30990976,52188032,52327040,31376000,30995072,52319104,52458112,31507072,
  30999168,31249024,31122048,31380096,31126144,31511168,31130240,31384192,
  31257216,60707712,31515264,31261312,31519360,31392384,43156096,43029120,
  34902656,38838912,34775680,43144192,39080960,42636288,38446080,43013248,
  42632320,47350400,39223936,35033728,38843008,34779776,47338496,39212032,
  38450176,47207552,39355008,35164800,38847104,34783872,51532800,39343104,
  51401856,39486080,35295872,38851200,34787968,39474176,38458368,55596160,
  39617152,35426944,38855296,34792064,59921408,39605248,38462464,39748224,
  35558016,38859392,34796160,39736320,63984768,39879296,35689088,38863488,
  34800256,39867392,38470656,43418240,35037824,43037312,34910848,47469568,
  43406336,42644480,47207680,51675776,43549312,35168896,43041408,34914944,
  51663872,43537408,51028992,51401984,43680384,35299968,43045504,34919040,
  43668480,60064384,43811456,35431040,43049600,34923136,43799552,43942528]
private def E38 : List Nat := [
  35562112,43053696,34927232,43930624,44073600,35693184,43057792,34931328,
  35172992,47235712,35046016,51794944,47731712,51033088,51402112,55620224,
  35304064,47239808,35050112,47862784,35435136,47243904,35054208,47993856,
  48136832,35566208,47248000,35058304,48124928,35697280,35062400,48256000,
  35308160,35181184,52057088,60326528,52200064,35439232,35185280,60314624,
  52188160,52331136,35570304,35189376,52319232,35701376,35193472,35443328,
  35316352,35574400,35320448,35705472,35324544,35578496,35451520,35709568,
  35455616,35713664,35586688,43422336,47358592,39232128,43168384,39105152,
  43406464,47338752,51679872,43553408,39363200,43172480,39109248,51664000,
  43537536,43684480,39494272,43176576,39113344,43815552,39625344,43180672,
  39117440,59413760,39756416,43184768,39121536,64246912,39887488,43188864,
  51556992,39367296,47366784,39240320,51033216,51533184,39498368,47370880,
  39244416,47862912,60199552,39629440,47374976,39248512,47993984,39760512,
  47379072,39252608,64377984,64116096,39891584,47383168,48256128,39502464,
  51565184,39375488,60330624,52204160,39633536,39379584,51045504,39764608,
  39383680,39895680,39637632,39510656,39768704,39514752,39899776,39772800]
private def E39 : List Nat := [
  39645824,39903872,39649920,39907968,43561600,43434624,47731968,47882880,
  43692672,43438720,47863040,48013952,43823744,47506048,43442816,43446912,
  44085888,51696256,43569792,60334720,52208256,43827840,51700352,43573888,
  52188416,51045632,43958912,51704448,43577984,44089984,43582080,43831936,
  43704960,43963008,43709056,44094080,43840128,44098176,47768192,51045760,
  47772288,47899264,56029824,47903360,47907456,48034432,52093568,52097664,
  60355200,52232832,52490880,38826752,34763520,38699776,30573312,34509568,
  30446336,38822784,34759552,38568832,34378624,38691840,38564864,43021056,
  34894592,30704384,34513664,30450432,43017088,34890624,42763136,34382720,
  42886144,42759168,47215360,35025664,30835456,34517760,30454528,47211392,
  35021696,46957440,34386816,47080448,46953472,51409664,35156736,30966528,
  34521856,30458624,51405696,35152768,34390912,51274752,51147776,35287808,
  31097600,34525952,30462720,55600000,35283840,55346048,34395008,55469056,
  35418880,31228672,34530048,30466816,59794304,35414912,59540352,34399104,
  59663360,59536384,35549952,31359744,34534144,30470912,35545984,34403200,
  35681024,31490816,34538240,30475008,35677056,34407296,42898176,30708480]
private def E40 : List Nat := [
  38707968,30581504,43148160,39084928,42767232,38577024,42886272,42759296,
  47346432,39219968,30839552,38712064,30585600,47342464,39216000,38581120,
  47080576,51540736,39351040,30970624,38716160,30589696,51536768,39347072,
  38585216,51274880,39482112,31101696,38720256,30593792,39478144,38589312,
  39613184,31232768,38724352,30597888,59925376,39609216,38593408,39744256,
  31363840,38728448,30601984,39740288,38597504,39875328,31494912,38732544,
  30606080,39871360,38601600,43414272,30843648,30716672,42775424,47080704,
  51671808,43545344,30974720,42910464,30720768,51667840,43541376,43676416,
  31105792,30724864,43672448,55354240,42783616,43807488,31236864,42918656,
  30728960,43803520,42787712,43938560,31367936,30733056,43934592,42791808,
  44069632,31499008,42926848,30737152,44065664,42795904,47739648,30978816,
  30851840,47870720,31109888,30855936,47866752,48001792,31240960,47112960,
  30860032,47997824,48132864,31372032,30864128,48128896,48263936,31503104,
  47121152,30868224,48259968,46990208,52065024,31113984,30987008,52061056,
  60322560,52196096,31245056,30991104,60318592,52192128,52327168,31376128,
  30995200,52323200,52458240,31507200,30999296,52454272,51184512,31249152]
private def E41 : List Nat := [
  31122176,59664000,31380224,31126272,56517504,56652544,31511296,31130368,
  56648576,31384320,31257344,60711808,31515392,31261440,31519488,63898368,
  31392512,43156224,39092992,43029248,34902784,38839040,34775808,43148288,
  39085056,42767360,38577152,43017344,42763392,47350528,39224064,35033856,
  38843136,34779904,47342592,39216128,38581248,47211648,46957696,51544832,
  39355136,35164928,38847232,34784000,51536896,39347200,38585344,51405952,
  39486208,35296000,38851328,34788096,55731200,39478272,38589440,55600256,
  39617280,35427072,38855424,34792192,59925504,39609344,38593536,39748352,
  35558144,38859520,34796288,39740416,38597632,39879424,35689216,38863616,
  34800384,39871488,38601728,43418368,35037952,43037440,34910976,47473664,
  43410432,46965760,42775552,47211776,51675904,43549440,35169024,43041536,
  34915072,51667968,43541504,42779648,43680512,35300096,43045632,34919168,
  55862272,43672576,42783744,55600384,60064512,43811584,35431168,43049728,
  34923264,43803648,42787840,43942656,35562240,43053824,34927360,43934720,
  44073728,35693312,43057920,34931456,44065792,47743744,35173120,47235840,
  35046144,51406208,51152256,47874816,55620352,35304192,47239936,35050240]
private def E42 : List Nat := [
  55993344,47866880,48005888,35435264,35054336,60187648,47997952,48136960,
  35566336,47248128,35058432,48129024,35697408,47252224,35062528,48260096,
  35308288,35181312,52061184,60326656,52200192,35439360,35185408,52192256,
  35570432,35189504,35701504,35193600,35443456,35316480,35574528,35320576,
  56656640,35705600,35324672,35578624,35451648,35709696,35455744,35713792,
  35586816,47358720,39232256,43168512,42775680,47342848,51680000,43553536,
  39363328,43172608,39109376,51668096,43541632,42779776,43684608,39494400,
  43176704,39113472,43672704,42783872,43815680,43180800,39117568,43803776,
  42787968,59925760,43946752,39756544,43184896,39121664,39887616,43188992,
  39125760,51557120,39367424,47366912,39240448,51156352,47878912,39498496,
  47371008,39244544,47867008,48009984,39629568,47375104,39248640,39760640,
  39252736,46986368,39891712,47383296,39256832,39502592,39375616,51172480,
  60330752,52204288,39633664,39379712,52192384,39764736,51573504,39383808,
  39895808,39387904,56398592,39637760,39510784,39768832,39514880,39899904,
  39518976,39772928,39645952,39904000,39650048,39908096,39781120,51688192,
  47497984,51799296,51668352,56009472,43438848,48014080,43823872,43442944]
private def E43 : List Nat := [
  44086016,43696896,43569920,51172608,60334848,52208384,43827968,43574016,
  52192512,43578112,43582208,43832064,43705088,44098304,44102400,51172736,
  55993856,52212480,52192640,47772416,51839744,48026368,47899392,56029952,
  47903488,56034048,47907584,60228352,48038656,60319360,52101888,60359424,
  52232960,52491008,43156352,39093120,43029376,34902912,38839168,34775936,
  43152384,39089152,42898432,38708224,43021440,42894464,47350656,39224192,
  35033984,38843264,34780032,47346688,39220224,47092736,38712320,47215744,
  47088768,51544960,39355264,35165056,38847360,34784128,51540992,39351296,
  51287040,38716416,51410048,51283072,39486336,35296128,38851456,34788224,
  55735296,39482368,55481344,38720512,55604352,55477376,39617408,35427200,
  38855552,34792320,59929600,39613440,38724608,59798656,39748480,35558272,
  38859648,34796416,39744512,63869952,38728704,63992960,39879552,35689344,
  38863744,34800512,39875584,38732800,47481728,43418496,47227776,35038080,
  43037568,34911104,47477760,43414528,47096832,42906624,47215872,51676032,
  43549568,35169152,43041664,34915200,51672064,43545600,42910720,43680640,
  35300224,43045760,34919296,43676672,42914816,55604480,43811712,35431296]
private def E44 : List Nat := [
  43049856,34923392,43807744,42918912,59798784,59671808,43942784,35562368,
  43053952,34927488,64254976,43938816,63993088,44073856,35693440,43058048,
  34931584,44069888,47743872,51426176,35173248,47235968,35046272,51803136,
  47739904,51410304,47874944,55620480,35304320,47240064,35050368,55997440,
  47870976,47109120,48006016,35435392,35054464,48002048,48137088,35566464,
  47248256,35058560,48268160,35697536,35062656,48264192,52069248,35308416,
  35181440,52065280,60326784,52200320,35439488,35185536,52196352,35570560,
  35189632,52462464,35701632,35193728,35443584,35316608,35574656,35320704,
  56656768,35705728,35324800,56652800,35578752,35451776,35709824,35455872,
  35713920,35586944,43422592,47358848,43168640,39105408,47477888,43414656,
  47096960,42906752,47346944,47092992,51680128,43553664,39363456,43172736,
  39109504,51672192,43545728,51291264,42910848,51541248,43684736,39494528,
  43176832,39113600,55866496,43676800,43815808,39625600,43180928,39117696,
  60060800,43807872,42919040,59929856,43946880,43185024,39121792,43938944,
  44077952,39887744,43189120,39125888,44070016,51557248,39367552,47367040,
  39240576,51803264,47105152,51541376,51287424,56005504,39498624,47371136]
private def E45 : List Nat := [
  39244672,47871104,55489664,39629696,47375232,39248768,60191872,48002176,
  47113344,39760768,47379328,39252864,48133248,47117440,48272256,39891840,
  47383424,39256960,48264320,39502720,51565440,39375744,60330880,52204416,
  39633792,39379840,60322944,52196480,39764864,51573632,39383936,39895936,
  51577728,39388032,39637888,39510912,39768960,39515008,56660864,39900032,
  39773056,39646080,39904128,39650176,39908224,51688320,43561856,47498112,
  51803392,51295488,51672448,47883136,43692928,47502208,43438976,47871232,
  43824000,47506304,43443072,48002304,47113472,48145280,43447168,44086144,
  43697024,43570048,60334976,52208512,43828096,51700608,43574144,43959168,
  51704704,44090240,51708800,43582336,43832192,43705216,43963264,43709312,
  43967360,43840384,44098432,43844480,48022400,47768448,52196736,51835776,
  47772544,51839872,47776640,60216192,47903616,56034176,47907712,60323456,
  52102016,60359552,52233088,60752768,43422720,47358976,39232512,43168768,
  39105536,47481984,43418752,47228032,43037824,47351040,47224064,51680256,
  43553792,39363584,43172864,39109632,51676288,43549824,51422336,43041920,
  51545344,43684864,39494656,43176960,39113728,55870592,43680896,43046016]
private def E46 : List Nat := [
  55739648,55612672,43815936,39625728,43181056,39117824,60064896,43811968,
  43050112,59933952,43947008,39756800,43185152,39121920,43943040,43054208,
  64128256,64001280,44078080,39887872,43189248,39126016,44074112,68199552,
  43058304,51557376,39367680,47367168,39240704,51807360,51426432,47236224,
  51545472,56005632,47879168,39498752,47371264,39244800,56001664,47875200,
  47240320,55739776,48010240,39629824,47375360,39248896,48006272,47244416,
  48141312,39760896,47379456,39252992,48137344,47248512,64128384,48272384,
  39891968,47383552,39257088,48268416,47252608,52073472,39502848,51565568,
  39375872,51434624,60331008,52204544,39633920,51569664,39379968,52200576,
  52335616,39764992,51573760,39384064,52331648,52466688,39896064,51577856,
  39388160,52462720,39638016,39511040,39769088,39515136,39900160,39519232,
  39773184,39646208,39904256,39650304,39908352,39781376,51688448,47498240,
  43435008,51807488,47744256,51426560,47236352,51676544,56009728,47883264,
  43693056,47502336,43439104,56001792,47875328,47240448,55616896,48014336,
  43824128,47506432,43443200,60196096,48006400,47244544,48145408,43955200,
  43447296,48137472,47248640,48276480,44086272,43451392,48268544,52077568]
private def E47 : List Nat := [
  51696640,43570176,52069632,55870976,60335104,52208640,43828224,51700736,
  43574272,60327168,52200704,52339712,43959296,51704832,43578368,51708928,
  43582464,52462848,43832320,43705344,43963392,43709440,44094464,43713536,
  43967488,43840512,44098560,43844608,43975680,51827712,55625088,51434880,
  60339200,52212736,48022528,47768576,60327296,52200832,51835904,47772672,
  51840000,47776768,47899648,60196480,47903744,47907840,48161792,48292864,
  48038912,48169984,55633408,60327552,52233216,59831936,47752320,51688576,
  43562112,47498368,43435136,51811584,47748352,51557632,47367424,51680640,
  51553664,56009856,47883392,43693184,47502464,43439232,56005888,47879424,
  55751936,47371520,55874944,48014464,43824256,47506560,43443328,60200192,
  48010496,47375616,60069248,48145536,43955328,47510656,43447424,64394496,
  48141568,64140544,47379712,48276608,44086400,47514752,43451520,48272640,
  47383808,52077696,43697280,51696768,43570304,56136960,52073728,51565824,
  55875072,60335232,52208768,43828352,51700864,43574400,60331264,52204800,
  60069376,52339840,43959424,51704960,43578496,52335872,64263680,44090496,
  51709056,43582592,52466944,51578112,43832448,43705472,43963520,43709568]
private def E48 : List Nat := [
  44094592,43713664,43967616,43840640,44098688,43844736,59966720,44102784,
  43975808,47764608,52073856,55752192,60339328,52212864,48022656,51831936,
  47768704,60331392,52204928,52343936,48153728,51836032,47772800,64525696,
  52336000,51574144,64394752,48284800,51840128,47776896,52467072,51578240,
  48026752,47899776,56538240,47903872,56530304,56034432,47907968,56661376,
  48292992,48297088,52229248,52233344,52081920,47891712,56141184,55887232,
  51697024,56010240,55883264,52212992,60212480,48022784,47768832,60335488,
  52209024,60081536,51701120,60204544,52344064,51836160,47772928,52340096,
  51705216,48284928,51840256,47777024,52471168,51709312,48026880,47899904,
  56403328,48157952,47904000,55899520,56034560,47908096,55903616,48039168,
  56411392,60335744,52352256,52098304,52229376,52487424,52233472,52364544,
  56157568,60470784,56407552,60216832,60339840,60212864,52352384,52098432,
  64665088,56538624,56030720,64534144,52483456,52102528,56669696,56034816,
  52229504,60732928,52233600,52491648,64669440,56686080,13660420,13533444,
  13791492,13922564,14053636,14184708,14315780,31207684,13672708,14188804,
  14319876,14450948,14582020,14061828,14323972,14455044,14065924,14196996]
private def E49 : List Nat := [
  43659524,14328068,14590212,43917700,44052740,14721284,47718788,14332164,
  14463236,14594308,14725380,52044164,14471428,14602500,18387204,18518276,
  18522372,18653444,18784516,18915588,18657540,18788612,18919684,22061316,
  23105796,22716676,23109892,22982916,23113988,22987012,23126276,34763012,
  38699268,30572804,34509060,30445828,38040580,34894084,30703876,34513156,
  30449924,42869764,47214852,35025156,30834948,34517252,30454020,47064068,
  35156228,30966020,34521348,30458116,50623492,35287300,31097092,34525444,
  30462212,35418372,31228164,34529540,30466308,35549444,31359236,34533636,
  30470404,35680516,31490308,34537732,30474500,39088388,30707972,38707460,
  30580996,42869892,39219460,30839044,38711556,30585092,39350532,30970116,
  38715652,30589188,39481604,31101188,30593284,39612676,31232260,38723844,
  39743748,31363332,38727940,30601476,39874820,31494404,30605572,43413764,
  30843140,42905860,30716164,43544836,30974212,30720260,43675908,31105284,
  43806980,31236356,43938052,31367428,44069124,31498500,30978308,30851332,
  47870212,31109380,30855428,48001284,31240452,48132356,31371524,31502596,
  52064516,31113476,52195588,31244548,52326660,31375620,31506692,31379716]
private def E50 : List Nat := [
  31510788,31383812,60846340,31514884,39092484,43028740,34902276,38838532,
  34775300,42243076,43000964,35033348,34779396,47326212,39199748,47195268,
  46433412,39354628,35164420,38846724,34783492,51520516,39330820,51389572,
  39485700,35295492,38850820,39461892,38065156,55583876,54822020,39616772,
  35426564,38854916,59909124,39747844,35557636,38859012,34795780,64103428,
  39724036,39878916,35688708,47227140,35037444,43036932,34910468,42251268,
  51675396,35168516,43041028,34914564,51651588,50635780,43680004,35299588,
  43045124,34918660,43656196,55584004,43811076,35430660,43049220,34922756,
  60040196,43787268,43942148,35561732,43053316,64234500,43918340,63972612,
  44073220,35692804,44049412,47235332,35045636,47874308,35303684,47239428,
  35049732,55976964,47850500,55584132,48005380,35434756,47243524,60171268,
  47981572,48136452,35565828,35696900,48243716,35307780,35180804,52199684,
  35438852,59778564,52330756,35569924,52306948,63972868,52461828,35700996,
  56525060,35574020,56501252,35705092,56632324,60719364,35578116,63973124,
  35709188,39231748,39104772,43394180,46441604,47326468,39362820,39108868,
  51651716,43525252,42255492,51520772,43684100,39493892,43656324,55715076]
private def E51 : List Nat := [
  43815172,39624964,43180292,60040324,43787396,59909380,39756036,43184388,
  39121156,44077316,39887108,44049540,42271876,51556612,47366404,39239940,
  46449796,50632068,56004868,47878404,39497988,47370500,39244036,55977092,
  47850628,55715204,48009476,39629060,47374596,39248132,47981700,59909508,
  48140548,39760132,47378692,39252228,48112772,64103812,48271620,39891204,
  39256324,39502084,39375108,52203780,39633156,39379204,60302468,52176004,
  59909636,52334852,39764228,51572996,39383300,64103940,52465924,39895300,
  68298244,56398084,39510276,59909764,56529156,39768324,55767300,64627844,
  39899396,39772420,39903492,39907588,43561220,43434244,50636164,56008964,
  47882500,43692292,43438340,47850756,55846276,43823364,43442436,60171524,
  47981828,48144644,43954436,47509764,43446532,48112900,64234884,48275716,
  44085508,48243972,51695876,43569412,56108292,50648324,55846404,43827460,
  51699972,43573508,60302596,60040708,52338948,43958532,51704068,43577604,
  64235012,52470020,44089604,43581700,52438276,43831556,43704580,56533252,
  43962628,64235140,44093700,56632580,60727556,43966724,60858628,44097796,
  60826884,47890692,47763716,54838660,50648452,55977476,48021764,50652548]
private def E52 : List Nat := [
  60171780,52343044,48152836,51835140,52307332,64366084,52474116,48283908,
  50660740,47898884,60171908,59029124,48156932,64628100,56501636,56668420,
  48288004,60731652,48161028,60862724,48292100,60346628,60433924,56370692,
  60302980,59033220,64628228,56501764,54851076,64497284,56672516,52482308,
  56632836,52355332,64759300,60696068,59045380,64497412,60866820,52486404,
  56549636,60485892,64628484,60870916,56680708,56684804,18784644,18919812,
  18530692,18661764,18792836,18796932,18801028,38171652,30704004,30835076,
  30454148,34521476,30462340,35271556,31228292,34529668,35402628,34533764,
  34009988,30839172,30970244,30589316,31101316,38719876,30593412,31232388,
  38723972,31363460,38728068,30601604,38732164,47068420,30974340,31105412,
  31236484,31367556,31109508,31240580,31371652,31113604,31244676,31248772,
  31379844,31519108,43136004,34783620,39465988,38196228,55587972,38200324,
  34795908,35688836,35037572,35168644,43041156,34914692,43529220,35299716,
  43660292,35430788,35561860,43053444,34926980,44053508,35172740,35434884,
  47985668,35565956,35697028,35307908,35438980,52179972,35570052,35701124,
  59167748,35574148,64631812,35705220,35578244,35709316,35713412,47330564]
private def E53 : List Nat := [
  43172228,51655812,50766980,55850116,43660420,42390660,55719172,39244164,
  47854724,55719300,39248260,39760260,39891332,39502212,52049028,54957572,
  39633284,39379332,60306564,39764356,39637380,39768452,39899524,39772548,
  39903620,39907716,47509892,43446660,46593284,68433284,54961668,43573636,
  51704196,43581828,43704708,64239236,43966852,44102020,52049284,51839364,
  59168132,47903108,68826500,48161156,48292228,48038276,54982148,64501380,
  56636932,64501508,60831236,56684932,22725124,22856196,22860292,27177476,
  27308548,34525700,34529796,34533892,34537988,30970372,38715908,31101444,
  39469956,30843396,30974468,31105540,43664260,31236612,43926404,42533764,
  48120708,56509316,35688964,50889988,35299844,42521604,44057604,55592452,
  35439108,59294724,35570180,35713540,55723524,50914436,60179716,43450884,
  50910468,50914564,43581956,56378884,64636420,56509956,26919556,27050628,
  27181700,27316868,27320964,27325060,38687748,38433796,42882052,47076356,
  30466692,34268036,34534020,35541892,34538116,30474884,42628228,30970500,
  39474052,30597764,30605956,47076612,31105668,43668356,43930500,52056964,
  43144196,39080964,38855300,34792068,35689092,38863492,34800260,38470660]
private def E54 : List Nat := [
  43406340,35299972,34923140,42660868,35439236,35574404,43668612,55727492,
  48125060,60183812,64247172,43451012,43582084,59438596,59438724,38577156,
  55350276,38589444,42783748,59552772,51668100,51537284,47867012,46978180,
  55731588,60187780,64382084,46986372,47867140,60056964,46986500,43451140,
  43582212,52323716,59553412,64382724,60843396,64513668,64513796,59569796,
  43156356,39093124,34902916,38839172,34775940,43152388,39089156,42898436,
  38708228,43021444,42894468,47350660,39224196,35033988,38843268,34780036,
  47346692,39220228,47092740,38712324,47215748,47088772,39355268,35165060,
  38847364,34784132,51540996,39351300,38716420,51410052,55739268,39486340,
  35296132,38851460,34788228,55735300,39482372,38720516,55604356,39617412,
  35427204,38855556,34792324,39613444,38724612,59798660,39748484,35558276,
  38859652,34796420,39744516,38728708,39879556,35689348,38863748,34800516,
  39875588,38732804,43418500,35038084,34911108,47477764,43414532,47096836,
  42906628,47215876,47088900,51676036,43549572,35169156,43041668,34915204,
  51672068,43545604,42910724,51410180,55870340,43680644,35300228,43045764,
  34919300,55866372,43676676,42914820,43811716,43049860,34923396,43807748]
private def E55 : List Nat := [
  42918916,43942788,35562372,43053956,34927492,43938820,42923012,44073860,
  35693444,43058052,34931588,44069892,42927108,51807108,47743876,35173252,
  35046276,51803140,47739908,47105028,51410308,56001412,47874948,35304324,
  35050372,55997444,47870980,47109124,55604612,48006020,35435396,35054468,
  60191748,48002052,47113220,48137092,47248260,35058564,48133124,47117316,
  48268164,48264196,47121412,35308420,35181444,55604740,52200324,35439492,
  51438468,35185540,52196356,52331396,35570564,35189636,52462468,35701636,
  35193732,52458500,35443588,55632772,35316612,56525700,35574660,35320708,
  56521732,56656772,35705732,35324804,56652804,60720004,35578756,35451780,
  35709828,35455876,35713924,35586948,43422596,47358852,39232388,43168644,
  47477892,43414660,47096964,42906756,47346948,47092996,51680132,39363460,
  39109508,51672196,43545732,42910852,51541252,39494532,43176836,39113604,
  55866500,43676804,42914948,55735556,43815812,39625604,43180932,39117700,
  43807876,42919044,43946884,39756676,43185028,39121796,43938948,44077956,
  39887748,43189124,39125892,44070020,42927236,47367044,51803268,51295364,
  47105156,51541380,51287428,56005508,47879044,39498628,39244676,55997572]
private def E56 : List Nat := [
  47871108,47109252,55735684,47375236,39248772,60191876,48002180,47113348,
  59929988,48141188,39760772,47379332,39252868,48133252,48272260,47383428,
  48264324,39502724,60330884,39379844,52196484,39764868,52466564,39895940,
  52458628,39637892,39510916,39768964,39515012,64648324,56521860,39900036,
  39519108,56652932,39773060,39646084,39904132,39650180,39908228,39781252,
  51815300,47105284,51672452,56009604,47883140,47502212,43438980,55997700,
  47871236,47109380,55866756,48014212,47506308,43443076,47113476,43447172,
  64386308,64255364,48276356,43451268,68580612,48264452,68449668,52065540,
  55866884,60323076,52196612,51307780,52470660,44090244,51708804,43582340,
  52458756,43832196,43705220,60454148,43963268,43709316,56521988,44094340,
  43967364,43840388,60716292,44098436,43844484,44102532,43975556,55997956,
  51831684,47768452,60323204,52196740,51835780,47772548,52327812,51839876,
  48026500,56025988,47899524,48157572,56030084,47903620,56522116,48288644,
  47907716,48161668,48034692,48292740,48038788,48296836,48169860,60323460,
  52351876,52097924,56673156,52482948,55510532,52355972,52228996,59700740,
  52487044,60359556,52233092,52364164,56550276,56423300,59700868,56681348]
private def E57 : List Nat := [
  56427396,56685444,60879748,47485956,43422724,47358980,39232516,43168772,
  39105540,47481988,43418756,47228036,43037828,47351044,47224068,51680260,
  43553796,39363588,43172868,39109636,51676292,43549828,51422340,43041924,
  51545348,43684868,39494660,43176964,39113732,55870596,43680900,43046020,
  55739652,43815940,39625732,43181060,39117828,60064900,43811972,43050116,
  59933956,59806980,43947012,39756804,43185156,39121924,43943044,43054212,
  64128260,44078084,39887876,43189252,39126020,44074116,43058308,51557380,
  47367172,51807364,51426436,47236228,51545476,51418500,56005636,47879172,
  39498756,47371268,39244804,56001668,47875204,47240324,55739780,48010244,
  47375364,39248900,60195972,48006276,47244420,48141316,39760900,47379460,
  39252996,48137348,48272388,39891972,47383556,39257092,48268420,39502852,
  51565572,39375876,51434628,55739908,52204548,39633924,39379972,51438724,
  52335620,51573764,39384068,39388164,51446916,56398852,39638020,39511044,
  59934340,39769092,39515140,56525956,39900164,55772164,39519236,39773188,
  39646212,39904260,39650308,39908356,64160772,39781380,47498244,51807492,
  47744260,51426564,47236356,51676548,51422596,56009732,47883268,43693060]
private def E58 : List Nat := [
  47502340,43439108,56001796,47875332,55620868,47240452,55870852,43824132,
  43443204,60196100,48006404,60065156,48145412,43447300,48137476,48276484,
  44086276,47514628,43451396,48268548,47252740,56140804,55886852,43697156,
  51696644,55870980,60335108,51700740,43574276,60327172,52200708,51438852,
  51704836,52331780,52470788,44090372,51708932,43582468,52462852,43832324,
  43705348,56395012,43963396,43709444,56526084,44094468,55903236,43713540,
  43967492,43840516,44098564,43844612,44102660,64291844,43975684,47891460,
  51827716,56132996,52069764,51434884,56002052,55621124,48022532,47768580,
  60327300,51438980,51835908,47772676,52474884,48284676,51840004,51447172,
  48026628,56026116,47899652,56395140,48157700,56030212,47903748,48288772,
  56034308,47907844,48161796,48034820,48292868,48038916,48296964,48169988,
  56395268,55633412,60327556,52352004,52098052,52483076,52102148,52356100,
  60355588,52229124,52487172,60359684,52233220,52491268,56550404,56423428,
  56681476,56427524,56685572,64685060,60879876,51815556,47752324,43562116,
  47498372,51811588,47748356,51557636,47367428,51680644,51553668,56009860,
  47883396,43693188,47502468,43439236,56005892,47879428,55751940,47371524]
private def E59 : List Nat := [
  55874948,55747972,48014468,43824260,47506564,43443332,60200196,48010500,
  59946244,47375620,60069252,59942276,48145540,43955332,47510660,43447428,
  64394500,48141572,47379716,64263556,48276612,44086404,47514756,43451524,
  48272644,47383812,68457860,55886980,51696772,52073732,55756036,51565828,
  55875076,51700868,43574404,60331268,52339844,43959428,51704964,52335876,
  51574020,52470916,68469892,51709060,43582596,52466948,51578116,56403076,
  43832452,43705476,56399108,60069508,56534148,43963524,43709572,56665220,
  44094596,43713668,56661252,55772420,60728452,43967620,43840644,64263940,
  44098692,43844740,60855556,44102788,64291972,43975812,51827844,56137092,
  52073860,55756164,51565956,56006148,55752196,60339332,52212868,47768708,
  60331396,52204932,60200452,52343940,47772804,64525700,52336004,51574148,
  52475012,48284804,51840132,52467076,51578244,48026756,56026244,47899780,
  60462468,60200580,56538244,48157828,56030340,47903876,56530308,55768452,
  56669316,56034436,47907972,48161924,48034948,48292996,48039044,48297092,
  48170116,52221060,60462596,60331652,52352132,52098180,56673412,52483204,
  56661508,55772676,52356228,60355716,52229252,59962884,52487300,60359812]
private def E60 : List Nat := [
  52233348,52491396,56550532,56423556,56681604,56427652,56685700,64685188,
  60880004,56145156,52081924,56018180,47891716,56141188,52077956,55887236,
  51697028,56010244,48022788,51832068,47768836,60335492,52209028,51701124,
  60204548,48153860,51836164,47772932,64529796,52340100,51705220,64398852,
  64271876,52475140,48284932,51840260,47777028,68724100,52471172,51709316,
  60216580,48026884,56026372,47899908,60466564,56538372,48157956,56030468,
  47904004,64660868,56534404,64398980,64272004,56669444,48289028,56034564,
  47908100,55903620,60732676,48162052,48035076,60728708,48293124,48039172,
  48297220,64423172,48170244,64292228,56157444,52094212,60466692,60335748,
  52352260,56161540,52098308,64660996,56534532,64530052,56673540,52483332,
  56165636,52102404,56665604,55903748,52356356,60355844,52229380,64792068,
  60728836,64276228,60867844,52487428,60359940,52233476,60859908,52491524,
  64554244,64292356,56550660,60486916,56423684,56681732,56427780,56685828,
  64685316,64292484,60880132,64292612,60474756,60347780,52221316,56157572,
  60470788,56407556,60216836,56026628,60339844,60212868,56542596,52352388,
  56161668,52098436,64665092,56538628,56030724,64534148,56673668,52483460]
private def E61 : List Nat := [
  56165764,52102532,68859396,56669700,56034820,68728452,60736900,52356484,
  60355972,52229508,64796164,60732932,60225028,64534276,64407300,52487556,
  52233604,68728580,52491652,64554372,52364676,68613636,64423428,60740996,
  64677252,56550788,60487044,56423812,64796292,60733060,60872068,56681860,
  60491140,56427908,60864132,60229252,56685956,64685444,56558980,60880260,
  60753284,60741124,56550916,60487172,56423940,64800388,64546436,60356228,
  64669444,64542468,60872196,56681988,56428036,60360324,56686084,64554628,
  60880388,60753412,60880516,64816772,60753540,64685828,59389576,30966152,
  50758536,42873992,42366088,31232392,30974344,60699528,47199368,38192136,
  51393672,35295624,38200328,35557768,47199496,35168648,51655688,51393800,
  42394632,43922440,48116744,52179976,56374280,54985736,60830728,47461512,
  43398280,47330568,51655816,39494024,42394760,59913480,47985800,56112264,
  50767240,55850376,54961544,52049160,52180232,60437768,60175880,64370184,
  68695432,48025992,64370440,68957576,64501512,60831240,68695816,64632584,
  68826888,39732104,42529672,42533768,56509320,43009160,51528712,51397768,
  38327304,39863304,43533320,48251912,50910216,52315144,47465608,52053128]
private def E62 : List Nat := [
  55723528,50914568,64243208,64374280,56640904,64767368,60835208,56509960,
  43144072,39080840,52056968,64639880,56513416,43537416,52319240,51795080,
  52319368,51664264,48125192,64640264,59438344,60184200,64640392,64509576,
  64640776,68966280,38597640,43541512,43934728,46978056,55993480,46978184,
  55731592,52323464,56517768,51164424,48129288,64251272,52061576,52323720,
  60450184,64644488,68577160,68708232,43156360,38839176,34775944,43152392,
  39089160,42898440,38708232,43021448,42894472,47350664,38843272,34780040,
  47346696,39220232,47092744,38712328,47215752,47088776,39355272,35165064,
  38847368,34784136,51541000,39351304,51287048,38716424,51410056,39486344,
  35296136,38851464,34788232,55735304,39482376,38720520,55604360,39617416,
  35427208,38855560,34792328,59929608,39613448,38724616,59798664,39748488,
  35558280,38859656,34796424,64123912,39744520,38728712,39879560,35689352,
  38863752,34800520,39875592,38732808,34911112,47477768,43414536,47096840,
  47215880,43549576,35169160,43041672,34915208,51672072,43545608,42910728,
  51410184,51283208,43680648,35300232,34919304,55866376,43676680,42914824,
  43811720,35431304,34923400,43807752,42918920,43942792,43938824,42923016]
private def E63 : List Nat := [
  63993096,44073864,44069896,42927112,35046280,47105032,51410312,51283336,
  47874952,47240072,35050376,55997448,47870984,47109128,55604616,55477640,
  48006024,35435400,35054472,48002056,47113224,59798920,59671944,48137096,
  35566472,47248264,48133128,48268168,35308424,35181448,35439496,35185544,
  52196360,52331400,35570568,35189640,52327432,52462472,35701640,35193736,
  35443592,35316616,56390664,56525704,35574664,35320712,56521736,56656776,
  35705736,35324808,60720008,35578760,35451784,60716040,60851080,35709832,
  35455880,60847112,59704328,35713928,47477896,43414664,47096968,42906760,
  47346952,47093000,51680136,43553672,39363464,39109512,51672200,43545736,
  42910856,51541256,55874440,43684744,39494536,39113608,55866504,43676808,
  55735560,43815816,39625608,43180936,39117704,43807880,42919048,43946888,
  39756680,39121800,64255112,43938952,42923144,44077960,47740040,51295368,
  47105160,51541384,51287432,47879048,39498632,47371144,39244680,55997576,
  47871112,47109256,55735688,47375240,60191880,48002184,59683976,47113352,
  59929992,47379336,39252872,64386184,48133256,47117448,47383432,55735816,
  60330888,39633800,51569544,39379848,52196488,51307656,52466568,39895944]
private def E64 : List Nat := [
  52458632,39637896,39510920,39768968,39515016,64648328,56521864,39900040,
  56652936,39773064,39646088,60855176,39904136,39650184,39908232,39781256,
  51815304,51688328,47105288,51672456,56009608,47502216,43438984,55997704,
  47109384,55866760,43443080,60192008,47113480,60061064,43447176,48276360,
  43451272,43570056,55493896,55866888,51700616,52196616,43578248,43832200,
  43705224,43963272,43709320,43967368,43840392,64255752,44098440,43844488,
  44102536,43975560,68450184,56017800,51827592,47764360,55997960,51831688,
  47768456,60323208,52196744,60192264,47772552,48026504,47899528,48157576,
  56030088,47903624,64648584,48288648,56034184,47907720,68842888,68581000,
  48161672,48034696,64386824,48292744,48038792,48296840,48169864,68581256,
  52220808,55502344,60323464,59688584,52097928,56522248,55506440,52482952,
  52102024,68843016,55510536,68712072,52355976,60355464,52229000,59700744,
  52487048,60359560,52233096,59704840,52491144,68712328,56550280,60486536,
  56423304,59700872,56681352,56427400,60847752,59704968,56685448,56558472,
  47485960,43422728,39232520,43168776,39105544,47481992,43418760,47228040,
  43037832,47351048,47224072,51680264,43553800,39363592,39109640,51676296]
private def E65 : List Nat := [
  43549832,51422344,43041928,51545352,51418376,43684872,39494664,43176968,
  39113736,55870600,43680904,43046024,55739656,43815944,39625736,43181064,
  39117832,60064904,43811976,43050120,59933960,43947016,39756808,43185160,
  39121928,64259208,43943048,43054216,64128264,44078088,39887880,43189256,
  39126024,44074120,43058312,51557384,47367176,51807368,47744136,51426440,
  47236232,51545480,51418504,39498760,56001672,47875208,55739784,48010248,
  39629832,47375368,60195976,48006280,47244424,64394248,48141320,47379464,
  39253000,64390280,48137352,47248520,64128392,48272392,47383560,39257096,
  48268424,47252616,39502856,52069512,55739912,52204552,39633928,51569672,
  39379976,60327048,52200584,51438728,59934216,52335624,39765000,39384072,
  52331656,51442824,52466696,39388168,52462728,56398856,39638024,39511048,
  55633032,59934344,56529928,39769096,39515144,56525960,56661000,39900168,
  55772168,39519240,56657032,60724232,39773192,39646216,60855304,39904264,
  39650312,60851336,39908360,39781384,51688456,47498248,51807496,47744264,
  51426568,47236360,51676552,51422600,47502344,56001800,47875336,55870856,
  48014344,43824136,47506440,43443208,60196104,48006408,48145416,43447304]
private def E66 : List Nat := [
  48137480,48276488,44086280,47514632,43451400,48268552,47252744,56132872,
  51434760,55870984,52200712,51704840,51708936,43582472,52462856,43832328,
  43705352,56395016,43963400,43709448,56526088,44094472,55903240,43713544,
  56657160,43967496,43840520,60859400,44098568,43844616,44102664,43975688,
  56133000,56002056,55621128,52212744,48022536,60327304,60196360,48153608,
  47772680,51447176,48026632,56538120,48157704,47903752,48288776,56034312,
  47907848,55641480,48161800,48034824,60863496,48292872,48038920,48296968,
  48169992,52220936,60327560,52098056,56526344,55641608,52356104,52229128,
  52487176,52233224,52491272,52364296,56550408,56681480,56427528,64685064,
  56558600,51815560,51688584,43562120,47498376,51811592,47748360,51557640,
  47367432,51680648,51553672,56009864,47883400,43693192,47502472,56005896,
  47879432,55751944,47371528,55874952,55747976,60077192,43824264,47506568,
  43443336,60200200,48010504,47375624,60069256,48145544,43955336,47510664,
  43447432,64394504,48141576,64140552,47379720,64263560,48276616,44086408,
  47514760,43451528,48272648,47383816,68457864,51696776,43570312,56136968,
  52073736,55756040,51565832,55875080,60335240,52208776,43828360,51700872]
private def E67 : List Nat := [
  60331272,51569928,60069384,52339848,43959432,51704968,43578504,64263688,
  52470920,44090504,51709064,43582600,43832456,43705480,60069512,56534152,
  43963528,43709576,56530184,64263816,44094600,43713672,56661256,43967624,
  43840648,60859528,44098696,43844744,60855560,44102792,43975816,52081800,
  51827848,56137096,52073864,55756168,51565960,56006152,60339336,52212872,
  47768712,60331400,52204936,51570056,60200456,48153736,51836040,47772808,
  52336008,51574152,52475016,48284808,52467080,51578248,48026760,47899784,
  60462472,56399240,59954568,55764360,60200584,59946632,56538248,48157832,
  56030344,47903880,56530312,55768456,48288904,56034440,47907976,48161928,
  48034952,60863624,48293000,48039048,60855688,48297096,48170120,52221064,
  56157320,52094088,60462600,59954696,55764488,60331656,56542344,52352136,
  56161416,52098184,56530440,56673416,52483208,52102280,52356232,60355720,
  52229256,60867720,52487304,52233352,59966984,52491400,52364424,56550536,
  60486792,56423560,60871816,56681608,56427656,56685704,56558728,60880008,
  56145160,52081928,56018184,47891720,56141192,52077960,55887240,51697032,
  56010248,55883272,52213000,48022792,51832072,47768840,60335496,60081544]
private def E68 : List Nat := [
  51701128,60204552,52344072,48153864,51836168,47772936,52340104,51705224,
  64398856,52475144,48284936,51840264,47777032,52471176,51709320,68593160,
  56407304,48026888,56026376,47899912,60466568,60085640,55895432,60204680,
  56538376,48157960,47904008,56534408,56669448,48289032,47908104,55903624,
  48162056,48035080,60863752,48293128,48039176,60859784,60097928,48297224,
  48170248,60474632,56411400,52221192,56157448,52094216,60466696,60335752,
  56542472,56161544,52098312,64661000,56534536,56673544,52483336,56165640,
  52102408,55903752,52356360,60355848,52229384,60867848,52487432,60359944,
  52233480,60859912,52491528,52364552,64292360,56550664,60486920,56423688,
  60094088,60871944,56681736,56427784,60860040,56685832,64685320,56558856,
  64292488,60880136,64816392,60474760,56411528,60347784,52221320,56157576,
  52094344,60470792,56407560,60216840,56026632,60339848,60212872,64669064,
  52352392,56161672,52098440,64665096,56538632,56030728,64534152,56673672,
  52483464,56165768,52102536,56669704,56034824,52356488,60355976,52229512,
  60732936,60225032,64534280,64407304,52487560,52233608,60864008,52491656,
  52364680,64423432,56550792,60487048,56423816,64665352,60872072,56681864]
private def E69 : List Nat := [
  60491144,56427912,60864136,56685960,64685448,56558984,64423560,60880264,
  64816520,64677384,56550920,60487176,56423944,64800392,64546440,60356232,
  64669448,60872200,56681992,60491272,56428040,68994696,60868232,60360328,
  68863752,56686088,64685576,56559112,60880392,64816648,60753416,65070728,
  60880520,69129992,68876040,64685832,68999048,22049292,34227084,22180364,
  22184460,22446604,22577676,22708748,22319628,22450700,22581772,22712844,
  22843916,22585868,22331916,22336012,22852108,22725132,22856204,22987276,
  22860300,22995468,26509836,30573068,34509324,30446092,34751372,42893836,
  30704140,30450188,34882444,42497036,30835212,30454284,35156492,30966284,
  30458380,35287564,31097356,34525708,35418636,31228428,30466572,35549708,
  31359500,35680780,38707724,30581260,43139980,42497164,47346188,30839308,
  30585356,39350796,30970380,38715916,51266700,31101452,38720012,30593548,
  39612940,31232524,30597644,59917196,39744012,31363596,38728204,64111500,
  47477260,30843404,42906124,30974476,43676172,31105548,42914316,31236620,
  42918412,43938316,31367692,30978572,47870476,31109644,47108620,48001548,
  31240716,47112716,48132620,31371788,31502860,31113740,51302924,56116108]
private def E70 : List Nat := [
  31244812,31375884,31248908,64635788,56509324,43029004,34902540,38838796,
  34775564,43140108,42505228,42501260,47350284,39223820,35033612,34779660,
  39354892,35164684,38846988,51528716,39485964,35295756,38851084,55723020,
  39617036,35426828,39748108,35557900,39879180,35688972,35037708,43037196,
  35168780,43041292,43680268,35299852,43811340,35430924,43049484,35561996,
  35693068,35172876,35045900,56001036,47874572,35303948,47858700,48005644,
  35435020,59786636,35566092,35697164,52068876,35308044,35181068,52199948,
  35439116,52184076,52331020,35570188,35189260,35701260,35193356,35443212,
  35705356,68175500,68961292,35713548,47358476,39232012,43168268,51552780,
  39363084,51528972,43684364,39494156,42521740,39625228,43180556,42525836,
  39756300,64242828,43926668,64111884,39887372,44057740,47878668,39498252,
  47370764,47858828,48009740,59945484,39629324,47374860,39760396,47378956,
  39891468,39502348,52204044,39633420,51569164,59917836,39764492,64112140,
  39895564,39768588,56509580,39899660,56640652,68306572,43434508,56009228,
  47882764,43692556,43438604,48013836,43442700,43954700,43446796,48121100,
  44085772,48252172,46728460,43696652,55854604,52208140,43827724,43573772]
private def E71 : List Nat := [
  50914572,52339212,51704332,52470284,44089868,52446476,43962892,55898636,
  56509708,44093964,56640780,43840012,44098060,47763980,56116620,52053388,
  55985676,48022028,60310924,59291148,48153100,48284172,56406540,48026124,
  56025612,59291276,56537612,48157196,47903244,48288268,56640908,64374540,
  65029516,56410636,52220428,56156684,55109132,60311180,59295372,56541708,
  52097548,64636428,52482572,68830732,52355596,64505612,52486668,56549900,
  56680972,68830988,56685068,69093132,65029900,27304588,26915468,27308684,
  27312780,30966412,43144076,30839436,30585484,30970508,38716044,31101580,
  38724236,30974604,31105676,31236748,31367820,30978700,31109772,31240844,
  31371916,31113868,56120204,31244940,30990988,60314508,31376012,31380108,
  64639884,56513420,35164812,38847116,39486092,35295884,38859404,35168908,
  43041420,51401996,43045516,43049612,35173004,35304076,35181196,51041292,
  55215628,35439244,35185292,52188172,35570316,35193484,35443340,60707852,
  43553420,43172492,43684492,39494284,43184780,43930764,39498380,47370892,
  39244428,39629452,39248524,47379084,39252620,39502476,39633548,51569292,
  39379596,39637644,39768716,39899788,39903884,39649932,47501964,47863052]
private def E72 : List Nat := [
  60052876,43446924,64247180,43573900,43963020,44094092,60708108,52057484,
  64378380,48026252,48157324,56029836,48288396,48161420,59438476,48292492,
  52220556,55240204,64509580,52232844,64640780,60839564,35156748,46965644,
  31105804,31245068,31249164,31380236,35296012,38851340,59573260,46965900,
  51537292,59925900,48129164,46986380,55350796,59545100,64120460,55862668,
  60056972,46986508,59549324,60188172,56518156,39093132,43029388,38839180,
  43152396,39089164,42898444,38708236,43021452,42894476,39224204,38843276,
  34780044,47346700,39220236,47092748,38712332,47215756,38847372,34784140,
  51541004,39351308,51287052,38716428,51410060,39486348,35296140,38851468,
  34788236,55735308,39482380,38720524,55604364,39617420,35427212,38855564,
  34792332,39613452,38724620,59798668,35558284,38859660,34796428,39744524,
  38728716,39879564,35689356,38863756,34800524,39875596,47481740,34911116,
  47477772,43414540,47096844,42906636,47215884,43041676,34915212,51672076,
  43545612,42910732,51410188,51283212,43045772,34919308,43676684,42914828,
  55604492,43811724,43049868,34923404,43807756,43053964,34927500,44073868,
  43058060,34931596,42927116,35046284,51803148,47739916,51295244,47105036]
private def E73 : List Nat := [
  51283340,47874956,35304332,35050380,55997452,47870988,55604620,48006028,
  35054476,48002060,35058572,48268172,35062668,52069260,35181452,55604748,
  55477772,35439500,35185548,52196364,59687948,35570572,35189644,35701644,
  35193740,52458508,35443596,35316620,59692044,35574668,35320716,35705740,
  56652812,60720012,35578764,35451788,35709836,35455884,35713932,47485836,
  47358860,47477900,43414668,47096972,42906764,47346956,47093004,51672204,
  43545740,51291276,42910860,51541260,39494540,43176844,39113612,55866508,
  43676812,42914956,55735564,43180940,39117708,43807884,42919052,59929868,
  43185036,39121804,42927244,51803276,47740044,51295372,47105164,51541388,
  56005516,47879052,39498636,39244684,55997580,47871116,55735692,55481740,
  60199820,47375244,39248780,48002188,59929996,47117452,47121548,52065420,
  51303564,55735820,55481868,60330892,39633804,39379852,52196492,59930124,
  64517260,39637900,39510924,59930252,39768972,55506060,39900044,39773068,
  39646092,39904140,39650188,39908236,39781260,51815308,47740172,47105292,
  51672460,56009612,55997708,47871244,47109388,55866764,55485836,43443084,
  48002316,60061068,43447180,48133388,64255372,68580620,48264460,56128780]
private def E74 : List Nat := [
  55493900,51303692,55866892,60334988,51700620,43574156,51307788,43578252,
  52327692,43582348,52458764,43832204,43705228,56390924,43963276,64255628,
  44094348,43713420,56653068,43967372,43840396,44098444,43844492,60847372,
  44102540,51827596,51303820,55997964,51831692,47768460,60323212,52196748,
  47772556,64517516,52458892,48026508,47899532,60192396,64664460,48157580,
  56030092,47903628,64648588,56522124,64386700,48288652,47907724,56653196,
  48161676,48034700,48292748,48038796,60847500,48296844,48169868,52220812,
  59692556,55502348,60323468,59688588,52097932,64648716,55506444,64517772,
  56653324,52355980,52229004,64779788,60716556,60867468,52487052,60359564,
  52233100,52491148,52364172,56550284,56423308,64779916,59700876,64648972,
  56681356,59704972,56685452,56558476,68843404,65042188,63899404,47485964,
  43422732,47358988,39232524,43168780,47481996,43418764,47228044,43037836,
  47351052,47224076,51680268,43553804,51553292,39363596,43172876,51676300,
  43549836,51422348,43041932,51545356,51418380,43684876,39494668,43176972,
  39113740,55870604,43680908,43046028,55739660,43815948,39625740,43181068,
  39117836,60064908,43811980,43050124,59933964,43947020,39756812,43185164]
private def E75 : List Nat := [
  39121932,43943052,43054220,64128268,44078092,39887884,43189260,39126028,
  44074124,43058316,51811340,51557388,39240716,51807372,47744140,51426444,
  47236236,51545484,51418508,56005644,47879180,39498764,39244812,56001676,
  47875212,55739788,48010252,39629836,48006284,47244428,59934092,48141324,
  47379468,39253004,48137356,47248524,48272396,39891980,47383564,39257100,
  48268428,47252620,52073484,39502860,56132748,51434636,55739916,52204556,
  39633932,39379980,52200588,51438732,52335628,39765004,52331660,52466700,
  39896076,51577868,39388172,52462732,51446924,39638028,39511052,55633036,
  39769100,39515148,55637132,56661004,39900172,55772172,39519244,39773196,
  39646220,39904268,39650316,39908364,39781388,47498252,51807500,47744268,
  51426572,47236364,51676556,51422604,56009740,43693068,47502348,43439116,
  56001804,47875340,55870860,48014348,47506444,43443212,60196108,48006412,
  47244556,60065164,48145420,43955212,47510540,43447308,48137484,47248652,
  48276492,44086284,43451404,47252748,43697164,56132876,60335116,52208652,
  43828236,43574284,52200716,43959308,51704844,43578380,51442956,52470796,
  44090380,43582476,52462860,43832332,43705356,60065420,43963404,43709452]
private def E76 : List Nat := [
  44094476,43713548,56657164,43967500,43840524,44098572,43844620,60851468,
  44102668,43975692,56017932,47891468,56002060,52212748,48022540,47768588,
  60327308,60196364,48153612,47772684,52331916,51443084,48284684,51840012,
  47776780,56407052,48026636,47899660,60196492,64664588,48157708,56030220,
  47903756,64652684,48288780,56034316,47907852,48161804,48034828,48292876,
  48038924,48296972,48169996,56411148,52220940,56157196,56395276,60327564,
  56542220,52352012,56526348,56165388,52102156,52356108,60355596,52229132,
  64521996,60867596,52487180,60359692,52233228,52491276,52364300,56550412,
  56423436,59831948,64653068,56681484,60490764,56427532,56685580,64816140,
  51815564,47752332,51688588,47498380,51811596,47748364,51557644,47367436,
  51680652,51553676,56009868,43693196,47502476,43439244,56005900,47879436,
  55751948,47371532,55874956,55747980,48014476,43824268,47506572,43443340,
  60200204,48010508,47375628,60069260,43955340,47510668,43447436,64394508,
  48141580,47379724,64263564,48276620,44086412,47514764,43451532,48272652,
  47383820,51696780,55756044,51565836,55875084,52208780,43828364,51700876,
  43574412,60331276,52204812,51569932,60069388,43959436,51704972,64525580]
private def E77 : List Nat := [
  51574028,64263692,51709068,43582604,51578124,43832460,43705484,43963532,
  43709580,64656652,56530188,55768332,44094604,43713676,55772428,60728460,
  43967628,43840652,59962636,44098700,43844748,44102796,43975820,56145036,
  56137100,52073868,55756172,51565964,56006156,55752204,60339340,48022668,
  47768716,60331404,52204940,60200460,47772812,52336012,51574156,64394764,
  48284812,51840140,47776908,51578252,48026764,47899788,55764364,60200588,
  64664716,56538252,48157836,47903884,47907980,48161932,48034956,48293004,
  48039052,48297100,48170124,52221068,55764492,60331660,64668812,52352140,
  52098188,64656908,56530444,64525964,52483212,56165516,52102284,52356236,
  52229260,52487308,60359820,52233356,52491404,52364428,56550540,56423564,
  56681612,56685708,56558732,56145164,52081932,56018188,47891724,51827980,
  56141196,55887244,51697036,56010252,55883276,60339468,48022796,51832076,
  47768844,60335500,52209036,51701132,60204556,48153868,51836172,47772940,
  52340108,51705228,64398860,52475148,48284940,51840268,47777036,52471180,
  51709324,56407308,48026892,47899916,60466572,56538380,48157964,47904012,
  56534412,56669452,48289036,47908108,56665484,55903628,60732684,48162060]
private def E78 : List Nat := [
  48035084,60863756,48293132,48039180,60859788,68613388,48297228,64423180,
  48170252,52221196,56157452,52094220,60466700,56542476,52098316,64661004,
  56534540,56673548,52483340,52102412,56665612,52356364,60355852,52229388,
  52487436,52233484,52491532,52364556,56550668,56423692,56681740,56427788,
  56685836,56558860,60880140,60753164,56411532,60347788,52221324,56157580,
  52094348,60470796,60216844,56026636,60339852,56542604,52352396,52098444,
  64665100,56538636,56030732,64534156,64407180,56673676,52483468,56165772,
  52102540,56669708,56034828,60736908,52356492,52229516,64534284,64407308,
  60867980,52487564,52233612,65062284,52491660,52364684,60741004,56550796,
  56423820,64796300,64415372,64665356,60872076,56681868,56427916,56685964,
  56558988,64804364,60741132,64677388,56550924,56423948,64800396,60737164,
  64546444,60356236,64669452,64542476,60872204,56681996,60491276,56428044,
  60868236,60360332,68863756,56686092,56559116,60880524,64816780,60753548,
  68876044,64685836,26649232,27042448,47731472,26915472,47997584,27046544,
  47993616,51171984,52191888,27050640,52322960,27181712,27312784,27054736,
  56382224,56513296,27316880,27189904,38699664,30573200,30446224,34894480]
private def E79 : List Nat := [
  30704272,34513552,35025552,30835344,35156624,30966416,35287696,31097488,
  34525840,55595920,35418768,31228560,34529936,31359632,35541904,31490704,
  39219856,30839440,38711952,39350928,30970512,38716048,39482000,31101584,
  38720144,31232656,30843536,46834576,43545232,30974608,43676304,31105680,
  43668368,43807376,31236752,31367824,31498896,31109776,31240848,31371920,
  31502992,56120208,52056976,31244944,31376016,52450192,56513424,56644496,
  60707728,43029136,34902672,39223952,35033744,39355024,35164816,39343120,
  39486096,35295888,39617168,35426960,35558032,39879312,35689104,35037840,
  35168912,43680400,35299984,43811472,35431056,35562128,35693200,68441104,
  35173008,47874704,35304080,35435152,35566224,48267920,35697296,68572176,
  35308176,35439248,60314640,35570320,51442320,64508944,52319248,35701392,
  68703248,52450320,60445712,56382480,56525456,35574416,35705488,68834320,
  35709584,69096464,47358608,39232144,47469712,43406480,51679888,43553424,
  39363216,43172496,43684496,39494288,43815568,39625360,43180688,47366800,
  39240336,47878800,39498384,39629456,39760528,47379088,39252624,48125072,
  39891600,47383184,39502480,39633552,39764624,39895696,39637648,56529552]
private def E80 : List Nat := [
  39768720,39899792,64160400,43434640,51029392,47882896,43438736,55989520,
  55223696,60183824,44085904,43569808,52057360,55858704,43827856,43573904,
  52188432,43958928,64247312,52470416,52450576,60053136,56513808,56664720,
  60859024,65033488,56017552,47891088,60211856,48022160,60315024,52188560,
  48153232,64509328,52319632,64378384,68703632,56382864,64640400,56513936,
  55244176,64378512,60708240,60347024,56156816,60315280,52351632,64640528,
  56514064,64509584,56672912,59438608,52486800,65061520,60879504,60752528,
  30704400,34517776,30462736,34530064,30839568,31101712,38724368,30597904,
  30974736,31105808,31236880,31109904,46977936,31240976,31114000,31245072,
  31515408,34788112,39879440,68183184,35037968,35169040,35300112,43045648,
  42791952,35173136,35308304,35439376,35570448,47358736,39232272,43553552,
  43815696,39625488,39117584,51557136,47366928,47375120,59925904,47379216,
  64382096,46986384,47383312,47867152,43442960,56124688,52061456,43574032,
  60318992,52192528,52323600,52454672,64644368,56648976,43967248,60843280,
  52061584,51831568,52323728,56518032,64382608,47907600,60843408,60319376,
  43156368,43029392,38839184,43152400,39089168,42898448,38708240,43021456]
private def E81 : List Nat := [
  42894480,47350672,39224208,35034000,38843280,34780048,47346704,39220240,
  47092752,38712336,47215760,47088784,39355280,51418000,38847376,34784144,
  39351312,51287056,38716432,51410064,51283088,55739280,39486352,55612304,
  35296144,38851472,34788240,55735312,39482384,38720528,55604368,39617424,
  35427216,38855568,34792336,59929616,39613456,38724624,59798672,59671696,
  39748496,38859664,34796432,39744528,38728720,63992976,39879568,35689360,
  38863760,34800528,39875600,38732816,35038096,43037584,34911120,47477776,
  43414544,47096848,42906640,47215888,51676048,43549584,43041680,34915216,
  51672080,43545616,42910736,51410192,51283216,43680656,35300240,43045776,
  34919312,55866384,43676688,42914832,55604496,43811728,43049872,34923408,
  43807760,42918928,43053968,34927504,43938832,42923024,44073872,44069904,
  47743888,35046288,47739920,51295248,47105040,51410320,47874960,35304336,
  47240080,35050384,55997456,47870992,47109136,55604624,35435408,35054480,
  48002064,47113232,47248272,48133136,47117328,48264208,52069264,35181456,
  51303440,35439504,51438480,35185552,52196368,51307536,35570576,35189648,
  52327440,35701648,35193744,52458512,35443600,55632784,35316624,35574672]
private def E82 : List Nat := [
  35320720,64648208,56521744,55505936,35705744,35324816,56652816,35578768,
  35451792,59700240,35709840,60847120,35713936,43422608,39232400,43168656,
  39105424,47477904,43414672,47096976,42906768,47346960,47093008,51680144,
  43553680,51553168,39363472,43172752,39109520,51672208,43545744,42910864,
  51541264,51287312,43684752,39494544,43176848,39113616,55866512,43676816,
  42914960,55735568,43815824,43180944,39117712,43807888,42919056,59929872,
  43185040,39121808,43938960,42923152,64124176,44070032,42927248,39240592,
  51803280,51295376,47105168,51541392,39498640,47371152,39244688,55997584,
  47871120,47109264,55735696,39629712,47375248,39248784,48002192,47113360,
  47379344,39252880,48133264,47383440,39256976,48264336,47121552,39502736,
  39375760,52065424,51303568,55735824,39633808,39379856,52196496,51307664,
  39764880,39383952,52327568,51311760,39388048,52458640,39637904,39510928,
  39768976,39515024,56521872,39900048,39519120,56652944,39773072,39646096,
  39904144,39650192,39908240,47498128,43434896,51803408,47740176,51295504,
  47105296,51672464,51291536,56009616,43692944,47502224,43438992,55997712,
  47871248,47109392,43824016,47506320,43443088,48002320,47113488,47510416]
private def E83 : List Nat := [
  43447184,48133392,64255376,68580624,47121680,68449680,51696528,43570064,
  52065552,51303696,55866896,43828112,51700624,43574160,52196624,51307792,
  43959184,43578256,52327696,51311888,44090256,51315984,43832208,56390928,
  59692304,55502096,43963280,43709328,56522000,44094352,43713424,43967376,
  43840400,63890704,44098448,43844496,44102544,43975568,56128912,52065680,
  51303824,55997968,47768464,52196752,51307920,48153488,47772560,52327824,
  51312016,52458896,51316112,56026000,47899536,55502224,48157584,47903632,
  56522128,55506320,64386704,48288656,47907728,48161680,48034704,63890832,
  59700624,48292752,48038800,48296848,52220816,55502352,60323472,56161168,
  64648720,56522256,64517776,52355984,52229008,60716560,52487056,52233104,
  52491152,52364176,56550288,59700880,56681360,59704976,56685456,63899280,
  69006224,63899408,47485968,43422736,39232528,39105552,47482000,43418768,
  47228048,43037840,47351056,47224080,51680272,43553808,51553296,39363600,
  43172880,39109648,51676304,43549840,51422352,43041936,51545360,51418384,
  43684880,39494672,43176976,39113744,55870608,43680912,55616656,43046032,
  55739664,43815952,39625744,43181072,39117840,60064912,43811984,59810960]
private def E84 : List Nat := [
  43050128,59933968,43947024,43185168,39121936,43943056,43054224,64128272,
  39887888,43189264,39126032,44074128,43058320,39240720,51807376,47744144,
  51426448,51545488,51418512,56005648,47879184,39498768,39244816,56001680,
  47875216,47240336,55739792,55612816,48010256,39629840,47375376,39248912,
  60195984,47244432,59934096,39253008,48137360,47248528,48272400,47252624,
  56132752,55739920,52204560,39633936,39379984,60327056,52200592,51438736,
  59934224,52335632,39765008,39384080,51442832,39896080,39388176,51446928,
  39638032,39511056,56529936,39769104,39515152,56525968,39900176,55772176,
  39519248,55641232,39773200,39646224,39904272,39650320,39908368,39781392,
  51807504,47744272,51426576,47236368,51676560,51422608,56009744,47883280,
  43693072,47502352,43439120,56001808,47875344,47240464,55870864,55616912,
  48014352,43824144,47506448,43443216,60196112,48006416,47244560,60065168,
  43955216,43447312,64390416,48137488,47248656,48276496,44086288,43451408,
  48268560,47252752,51696656,43570192,56132880,52069648,51434768,55617040,
  60335120,52208656,43828240,51700752,43574288,60327184,51438864,60065296,
  51704848,43578384,64521488,51442960,64259600,51708944,43582480,52462864]
private def E85 : List Nat := [
  51447056,43832336,43705360,43963408,43709456,64652560,56526096,44094480,
  55903248,43713552,43967504,43840528,44098576,43844624,44102672,43975696,
  51827728,56133008,51434896,56002064,60339216,52212752,48022544,51831824,
  47768592,60327312,52200848,51438992,47772688,52331920,51443088,48284688,
  47776784,51447184,48026640,56026128,47899664,56395152,55633296,48157712,
  56030224,47903760,64652688,56526224,55637392,48288784,47907856,56657296,
  48161808,48034832,48292880,60228624,48038928,48296976,48170000,65045904,
  52220944,55633424,52352016,56161296,52098064,64652816,56526352,52483088,
  56165392,52102160,56657424,52356112,60355600,52229136,52487184,52233232,
  68978192,60851728,52491280,52364304,56550416,56423440,56681488,56427536,
  56685584,56558608,60752912,51815568,47752336,43562128,47498384,43435152,
  51811600,47748368,51557648,47367440,51680656,51553680,56009872,43693200,
  47502480,43439248,56005904,47879440,55751952,47371536,55874960,48014480,
  43824272,47506576,60200208,48010512,47375632,60069264,48145552,43955344,
  43447440,64394512,48141584,64140560,47379728,64263568,48276624,44086416,
  47514768,43451536,68588816,48272656,47383824,43697296,51696784,43570320]
private def E86 : List Nat := [
  56136976,55756048,51565840,52208784,43828368,51700880,43574416,60331280,
  52204816,60069392,43959440,51704976,43578512,52335888,44090512,51709072,
  43582608,52466960,51578128,43832464,43705488,59954448,60069520,43963536,
  55899280,43709584,64656656,56530192,44094608,55903376,43713680,55772432,
  43967632,43840656,64152848,64136976,44098704,43844752,59966736,44102800,
  43975824,56145040,56137104,52073872,56006160,52212880,48022672,51831952,
  47768720,60331408,52204944,51570064,60200464,52343952,48153744,51836048,
  47772816,52336016,52475024,47776912,52467088,51578256,56407184,48026768,
  56026256,47899792,60462480,48157840,47903888,56530320,64140944,56669328,
  48288912,56661392,55772560,48161936,48034960,60724624,64395024,64141072,
  48293008,60228752,48039056,60855696,59966864,48297104,48170128,52221072,
  52352144,64656912,52483216,52102288,55772688,52356240,60355728,52229264,
  64153104,59962896,52487312,60359824,52233360,59966992,52491408,52364432,
  56550544,60486800,56423568,59963024,64657168,56681616,56427664,60855952,
  59967120,56685712,64685200,56558736,56145168,52081936,56018192,51827984,
  47764752,56141200,52077968,55887248,51697040,56010256,55883280,60339472]
private def E87 : List Nat := [
  52213008,48022800,60335504,52209040,51701136,60204560,52344080,48153872,
  51836176,47772944,64529808,52340112,64275856,51705232,64398864,52475152,
  48284944,51840272,47777040,52471184,51709328,68593168,56407312,48026896,
  47899920,60085648,55895440,60204688,60077712,56538384,48157968,47904016,
  64398992,64272016,56669456,48289040,56034576,47908112,55903632,48162064,
  48035088,48293136,60228880,48039184,48297232,48170256,64292240,52221200,
  52094224,60466704,60085776,55895568,60335760,64668944,56542480,52352272,
  56161552,52098320,64661008,56534544,64530064,56673552,52483344,56165648,
  52102416,56665616,55903760,60736784,52356368,52229392,64530192,60867856,
  52487440,60359952,52233488,52491536,52364560,56550672,56423696,64792208,
  56681744,56427792,56685840,56558864,60880144,60753168,60474768,60347792,
  52221328,52094352,60470800,60216848,56026640,60339856,60212880,56542608,
  52352400,52098448,64665104,56030736,64534160,64407184,56673680,52483472,
  56165776,52102544,56669712,56034832,60736912,52356496,60355984,52229520,
  64415248,60225040,64534288,64407312,60867984,52487568,60360080,52233616,
  52491664,52364688,64804240,60741008,56550800,56423824,64796304,60733072]
private def E88 : List Nat := [
  64665360,64411408,60872080,56681872,56427920,60864144,60229264,56685968,
  56558992,65070480,60880272,64816528,64423696,64804368,60741136,64677392,
  56550928,60487184,56423952,64800400,60737168,64546448,60356240,64669456,
  64542480,68998672,60872208,56682000,56428048,68994704,60868240,60360336,
  68863760,56686096,56559120,65062544,60880400,64816656,60753424,65062672,
  65070736,69006992,60880528,64816784,60753552,69130000,65066768,64685840,
  68999056,30573332,34759572,34378644,34894612,30704404,34382740,35025684,
  30835476,35156756,30966548,34521876,51274772,35287828,31097620,42898196,
  38707988,30839572,30970644,38716180,39482132,31101716,39613204,31232788,
  39744276,39875348,47096596,42906388,47080724,30974740,42910484,30720788,
  31105812,31236884,31367956,31499028,30978836,47104788,31109908,48001812,
  31240980,31372052,31503124,31114004,51303188,31245076,31507220,59691796,
  31249172,55501588,31380244,55505684,31511316,31384340,31515412,65037204,
  39093012,38577172,35033876,38843156,39486228,34792212,34910996,34915092,
  35300116,34919188,34923284,35574548,47473812,43410580,46965908,46961940,
  43553556,39363348,39109396,43684628,43672724,47366932,39244564,48010004]
private def E89 : List Nat := [
  39629588,47375124,39760660,47379220,47383316,39375636,52335380,51164436,
  51160468,56009492,55993620,46978324,48014100,48129300,48276244,43569940,
  43827988,43574036,60318996,52192532,52323604,56517908,43967252,60712212,
  55993876,48022292,47768340,60319124,64513428,52323732,48026388,56386964,
  56537876,48157460,56518036,56668948,48288532,56649108,48161556,60224276,
  64422676,67958164,52220692,60355348,52364052,64775828,64644884,56681236,
  59573908,65065748,56685332,65069844,69101332,43156372,38839188,43152404,
  39089172,42898452,38708244,43021460,42894484,47350676,39224212,47223700,
  38843284,34780052,47346708,39220244,38712340,47215764,38847380,34784148,
  51541012,39351316,38716436,51410068,39486356,35296148,38851476,34788244,
  55735316,39482388,38720532,55604372,39617428,38855572,34792340,59929620,
  39613460,38724628,59798676,35558292,38859668,34796436,64123924,39744532,
  38728724,63992980,35689364,38863764,34800532,39875604,38732820,47227796,
  35038100,43037588,34911124,47477780,42906644,47215892,47088916,51676052,
  43549588,35169172,43041684,34915220,51672084,43545620,42910740,43680660,
  35300244,43045780,34919316,43676692,55485460,42914836,55604500,43049876]
private def E90 : List Nat := [
  34923412,43807764,43938836,63993108,35693460,44069908,47743892,35173268,
  47235988,35046292,51295252,47105044,51410324,35050388,55997460,47870996,
  55489556,47109140,60195732,47244180,35054484,48002068,59683860,47248276,
  48133140,47117332,48268180,48264212,35181460,51303444,35439508,35185556,
  51307540,35570580,35189652,51311636,35443604,55632788,59692052,35574676,
  35320724,64648212,55505940,56656788,35705748,35324820,35578772,59700244,
  35709844,35455892,60847124,42906772,47346964,47093012,51680148,43553684,
  43172756,39109524,51672212,43545748,42910868,51541268,51287316,39494548,
  43176852,39113620,55866516,43676820,42914964,55735572,43815828,39117716,
  60060820,43807892,42919060,59929876,43185044,39121812,64255124,43938964,
  44070036,42927252,47367060,51803284,47740052,47105172,51541396,51287444,
  39498644,47371156,39244692,55997588,47871124,47109268,55735700,60199828,
  39629716,47375252,39248788,60191892,48002196,47113364,47379348,48133268,
  47383444,48264340,55493780,51303572,55481876,39633812,39379860,52196500,
  39764884,39383956,52327572,52458644,39768980,39515028,39900052,39773076,
  39646100,60716180,39904148,39650196,60847252,47498132,51803412,51295508]
private def E91 : List Nat := [
  47105300,51672468,47502228,43438996,47871252,47109396,55866772,60203924,
  43443092,60192020,48002324,47113492,60061076,47510420,43447188,48133396,
  47514516,43451284,48264468,51696532,55493908,51303700,55866900,43828116,
  51700628,43574164,60323092,52196628,59688212,51704724,43578260,51708820,
  43582356,43832212,56390932,55502100,43963284,43709332,56522004,44094356,
  43713428,56653076,43967380,59700500,44098452,60847380,59704596,56128916,
  55494036,51303828,55997972,52196756,51307924,60192276,48153492,51835796,
  47772564,52327828,47776660,52458900,48026516,56026004,47899540,48157588,
  56030100,47903636,64648596,56522132,64386708,48288660,56034196,47907732,
  48161684,48034708,48292756,48038804,60847508,68089236,60347284,52220820,
  55502356,60323476,59688596,52351892,52097940,56522260,55510548,52355988,
  60355476,52229012,63890964,64517908,52487060,60359572,52233108,60847636,
  68712212,52491156,52364180,56550292,56423316,60716692,59700884,64648980,
  56681364,69129108,65065876,56685460,56558484,63899284,68843412,65069972,
  60752788,69105428,65042196,63899412,68974484,68085652,47485972,43422740,
  39232532,43168788,47482004,43418772,47228052,43037844,47351060,47224084]
private def E92 : List Nat := [
  51680276,43553812,39363604,43172884,39109652,51676308,43549844,51422356,
  43041940,51545364,51418388,43684884,39494676,43176980,55870612,43680916,
  43046036,55739668,43815956,39625748,43181076,60064916,43811988,43050132,
  59933972,43185172,39121940,43943060,43054228,43189268,44074132,43058324,
  39240724,51807380,51426452,47236244,51545492,56005652,39498772,47371284,
  39244820,56001684,47875220,47240340,55739796,60199956,48010260,39629844,
  39248916,60195988,48006292,59934100,48137364,47248532,47252628,39502868,
  39375892,55739924,52204564,39633940,39379988,60327060,52200596,59934228,
  39384084,51442836,39896084,39388180,56398868,39638036,39511060,55637140,
  39900180,55772180,39773204,39646228,39904276,39650324,59835540,39908372,
  39781396,51815444,47498260,51807508,51426580,47236372,51676564,51422612,
  47883284,43693076,47502356,56001812,47875348,47240468,55870868,43824148,
  43443220,60196116,48006420,47244564,60065172,47510548,43447316,48137492,
  47248660,43451412,48268564,51696660,43574292,60327188,52200724,51438868,
  43959316,43578388,44090388,51708948,43582484,43832340,43705364,55633172,
  43963412,43709460,64652564,44094484,56657172,68211988,55641364,43967508]
private def E93 : List Nat := [
  43840532,44098580,43844628,60851476,44102676,52069780,51434900,56002068,
  55621140,60327316,60196372,51835924,47772692,52331924,47776788,52462996,
  56026132,47899668,48157716,56030228,47903764,56526228,64390804,48288788,
  47907860,55641492,48161812,48034836,48292884,48038932,48296980,48170004,
  52220948,56157204,52093972,55633428,52352020,56161300,52098068,56526356,
  55637524,52483092,52102164,56657428,55641620,52356116,60355604,52229140,
  59831828,60867604,52487188,60359700,52233236,60851732,52491284,52364308,
  65046036,56550420,56423444,59831956,56681492,56427540,60851860,59836052,
  56685588,56558612,60879892,51815572,47752340,51688596,47498388,43435156,
  51811604,47748372,51557652,47367444,51680660,51553684,56009876,47883412,
  55882900,43693204,47502484,43439252,56005908,47879444,55751956,47371540,
  55874964,48014484,43824276,47506580,43443348,60200212,48010516,47375636,
  60069268,48145556,43955348,43447444,64394516,48141588,47379732,64263572,
  48276628,44086420,43451540,48272660,43697300,43570324,56136980,55756052,
  51565844,55875092,52208788,43828372,43574420,60331284,52204820,51569940,
  52339860,43959444,43578516,51709076,51578132,43832468,60069524,56534164]
private def E94 : List Nat := [
  43963540,43709588,44094612,43967636,43840660,44098708,43844756,59966740,
  44102804,43975828,64161044,56137108,52073876,51565972,56006164,55752212,
  60331412,52204948,51570068,60200468,59946516,48153748,51836052,47772820,
  64525716,51574164,52475028,51840148,47776916,52467092,51578260,48026772,
  60200596,48157844,56030356,48288916,56661396,48161940,48034964,60724628,
  59962772,48293012,48039060,60855700,48297108,48170132,52094100,60462612,
  55764500,60331668,52352148,56161428,64525972,52483220,55772692,52356244,
  52229268,64526100,52487316,52233364,52491412,52364436,56550548,56423572,
  64788116,64657172,56681620,56427668,56685716,56558740,65050388,64161556,
  56145172,52081940,47891732,56141204,52077972,55887252,51697044,56010260,
  55883284,60339476,60212500,48022804,60335508,52209044,60081556,51701140,
  60204564,52344084,51836180,47772948,64529812,52340116,51705236,64398868,
  52475156,48284948,51840276,52471188,51709332,56407316,60216596,48026900,
  56026388,60466580,56403348,60085652,55895444,60204692,60077716,48157972,
  47904020,64660884,56534420,56669460,48289044,47908116,48162068,48035092,
  60728724,48293140,48039188,60859796,48297236,48170260,68482452,64292244]
private def E95 : List Nat := [
  60347668,52221204,60466708,56403476,55895572,60335764,60081812,64661012,
  64530068,56673556,52102420,56665620,52356372,60355860,52229396,64284180,
  64530196,52487444,52233492,52491540,52364564,56550676,56423700,64661268,
  56681748,56427796,56685844,56558868,60880148,56411540,60347796,52221332,
  52094356,60470804,56407572,60216852,56026644,60339860,60212884,64669076,
  56542612,52352404,52098452,64665108,56538644,56030740,64534164,64407188,
  56673684,52483476,56165780,52102548,56669716,56034836,68728468,64800148,
  60736916,52356500,60355988,52229524,60732948,60225044,64534292,60867988,
  52487572,52233620,60864020,60229140,65062292,52491668,64554388,52364692,
  65058324,60741012,56550804,60487060,56423828,64796308,60733076,60225172,
  64665364,60872084,56681876,56427924,60864148,60229268,68859668,65066388,
  56685972,56558996,60880276,60753300,68990868,68609940,60741140,64677396,
  56550932,60487188,56423956,64800404,60737172,64546452,60356244,64669460,
  64542484,56682004,60491284,56428052,60868244,60360340,65066516,56686100,
  56559124,64554644,60880404,60753428,64554772,65070740,69006996,60880532,
  64816788,60753556,69130004,65066772,68876052,64685844,43156376,43029400]
private def E96 : List Nat := [
  38839192,43152408,42898456,38708248,43021464,42894488,47350680,39224216,
  34780056,47346712,39220248,47092760,38712344,47215768,47088792,51544984,
  38847384,34784152,51541016,39351320,38716440,51410072,35296152,38851480,
  34788248,39482392,38720536,55604376,38855576,34792344,39613464,38724632,
  39744536,38728728,63866008,39875608,68187288,34911128,47477784,43414552,
  42906648,47215896,47088920,43549592,43041688,51672088,43545624,51291160,
  42910744,51410200,35300248,43045784,34919320,55866392,43676696,55604504,
  34923416,43807768,64255000,43938840,42923032,35173272,35046296,51295256,
  47105048,51410328,35304344,35050392,47871000,55489560,47109144,55604632,
  35435416,35054488,48002072,59683864,47113240,59798936,48133144,47117336,
  63993240,35308440,56128536,52065304,51303448,55604760,55477784,52200344,
  35439512,35185560,60322840,52196376,35570584,35189656,64517144,52327448,
  52458520,35443608,59799192,35574680,64648216,56521752,56652824,55510040,
  35709848,35455896,60847128,65041432,68088856,68188056,68061080,47358872,
  47477912,43414680,47096984,42906776,47346968,51672216,43545752,51291288,
  42910872,51541272,39494552,43176856,39113624,43676824,42914968,55735576]
private def E97 : List Nat := [
  43180952,39117720,43807896,42919064,59929880,64124184,51295384,47105176,
  51541400,56005528,39498648,39244696,55997592,47871128,47109272,55735704,
  39629720,39248792,60191896,48002200,47113368,59930008,64386200,48133272,
  47117464,68580504,48264344,47121560,55755672,52065432,51303576,55735832,
  52204440,39633816,39379864,60322968,52196504,51307672,52458648,39637912,
  55763864,39510936,56390808,55501976,59930264,59676312,39768984,39515032,
  39900056,51815320,51803416,47740184,47105304,51672472,47502232,55997720,
  47871256,47109400,55866776,48014232,43443096,60192024,48002328,60061080,
  59680152,64386328,48133400,68580632,48264472,51696536,56128792,52065560,
  55493912,51303704,55866904,55485976,52208536,51700632,43574168,60323096,
  52196632,51307800,60061208,43959192,64517400,52327704,51311896,68711704,
  68449816,43832216,43705240,60454168,56390936,60061336,43963288,43709336,
  64648472,56653080,64779544,64255768,43844504,68973848,60847384,69104920,
  56128920,52065688,55494040,51303832,55997976,55490072,48022424,60323224,
  52196760,51307928,60192280,59684376,64517528,52327832,52458904,51316120,
  68580888,48026520,60454296,59692440,60192408,59684504,48157592,64648600]
private def E98 : List Nat := [
  56522136,55506328,64386712,56653208,55510424,68581016,48034712,64779672,
  60716440,59700632,64386840,60847512,68073368,56157080,60454424,56391192,
  59692568,55502360,60323480,56542104,64648728,56522264,55506456,64517784,
  68843032,55510552,68712088,59700760,68712216,68089368,68712344,56550296,
  64779928,60716696,59700888,64648984,56681368,60847768,68085400,59704984,
  68843288,56685464,68089496,63899288,68081560,69105432,65042200,68089624,
  63899416,47485976,43422744,39232536,43168792,39105560,47482008,43418776,
  47228056,43037848,47351064,47224088,51680280,43553816,39363608,43172888,
  51676312,43549848,51422360,43041944,51545368,51418392,43684888,39494680,
  43176984,39113752,55870616,43680920,43046040,55739672,43815960,39625752,
  43181080,60064920,43811992,43050136,43054232,43189272,44074136,43058328,
  47367192,47236248,51545496,51418520,39498776,47371288,55620760,47240344,
  55739800,48010264,60195992,48006296,47244440,59934104,48137368,47252632,
  55755800,39633944,51569688,39379992,60327064,52200600,51438744,39896088,
  56398872,39638040,55763992,55633048,55637144,55772184,55641240,39773208,
  59962392,39646232,39904280,39650328,39908376,39781400,64029848,47498264]
private def E99 : List Nat := [
  51807512,47744280,47236376,51676568,51422616,56001816,47875352,47240472,
  55870872,55616920,48014360,60196120,48006424,60065176,48137496,64259480,
  48268568,55617048,43828248,51700760,60327192,52200728,43959320,64005656,
  51447064,60085272,43832344,59823384,55633176,60065432,43963416,64017688,
  55637272,64259736,56657176,68211992,55641368,60728344,43967512,43840536,
  64783640,60720408,59831576,44098584,43844632,60851480,44102680,43975704,
  69109016,56133016,51434904,56002072,55621144,48022552,60327320,51439000,
  52463000,48026648,47899672,60196504,48157720,56526232,64017816,55637400,
  48288792,68212120,48161816,48034840,64021912,59831704,48292888,59835800,
  48296984,48170008,64030104,52220952,56395288,59823640,55633432,60327576,
  52352024,52098072,55637528,64521880,52483096,52356120,52229144,59831832,
  52487192,59835928,52491288,68220440,64030232,56550424,56423448,64784024,
  60720792,64022168,59831960,64653080,56681496,68216472,59836056,56685592,
  65046168,68220568,64030360,60879896,65046296,68220696,64030488,68216728,
  51815576,47752344,51688600,47498392,51811608,47748376,51557656,47367448,
  51680664,51553688,56009880,47883416,43693208,56005912,47879448,55751960]
private def E100 : List Nat := [
  47371544,55874968,55747992,48014488,43824280,47506584,43443352,60200216,
  48010520,47375640,60069272,43955352,64394520,48141592,47379736,43451544,
  48272664,47383832,68457880,52077720,43697304,51696792,43570328,56136984,
  52073752,55756056,51565848,55875096,55748120,43828376,51700888,43574424,
  60331288,51569944,60069400,43959448,64525592,52335896,51574040,44090520,
  52466968,43832472,56399128,60069528,59942552,43963544,43709592,64263832,
  44094616,43713688,43967640,43840664,59962648,44098712,43844760,60855576,
  59966744,44102808,43975832,68458392,56137112,52073880,55756184,51565976,
  56006168,60339352,51831960,60331416,52204952,51570072,60200472,51574168,
  51578264,68589080,47899800,60462488,60200600,48157848,47903896,56530328,
  48288920,56661400,55772568,48161944,48034968,59962776,48293016,48039064,
  60855704,59966872,48297112,48170136,64161176,52221080,60462616,56399384,
  55764504,60331672,59950744,52352152,64656920,56530456,52483224,52356248,
  52229272,59962904,52487320,59967000,52491416,56550552,56423576,59963032,
  56681624,60855960,59967128,56685720,56558744,60880024,60753048,56145176,
  47891736,56141208,52077976,55887256,51697048,56010264,52213016,48022808]
private def E101 : List Nat := [
  60335512,52209048,60081560,51701144,60204568,51836184,47772952,64529816,
  51705240,64398872,52475160,51840280,47777048,68724120,52471192,51709336,
  68593176,48026904,56026392,47899928,56403352,60085656,55895448,60204696,
  48157976,47904024,56534424,56669464,48289048,47908120,56665496,48162072,
  48035096,60728728,60863768,48293144,48039192,65058072,48297240,48170264,
  64292248,68593560,60466712,60335768,60081816,64661016,56673560,52356376,
  52229400,64276248,52487448,52233496,52491544,64554264,56550680,56423704,
  56681752,56427800,56685848,56558872,60880152,60753176,60474776,56411544,
  60347800,52221336,56157592,52094360,60470808,56407576,60216856,56026648,
  60339864,60212888,56542616,52352408,56161688,64665112,56030744,64534168,
  64407192,56673688,52483480,56165784,56034840,52356504,60355992,52229528,
  64796184,64534296,64407320,60867992,52487576,60360088,52233624,68990488,
  60229144,68601624,52491672,64554392,52364696,60741016,64677272,56550808,
  60487064,56423832,64796312,64665368,60872088,56681880,60491160,56427928,
  60864152,56685976,56559000,60880280,60753304,64804376,60741144,64677400,
  56550936,56423960,64800408,60737176,64546456,60356248,64669464,64542488]
private def E102 : List Nat := [
  60872216,56682008,60491288,56428056,68994712,60868248,60360344,68863768,
  65066520,56686104,56559128,65070616,60880408,68994968,69133976,65070744,
  69007000,60880536,64816792,60753560,65066776,68876056,64685848,68999064,
  47359004,39232540,47482012,43418780,47228060,43037852,47351068,47224092,
  51553308,39363612,51676316,51422364,43041948,51545372,51418396,55874588,
  43684892,39494684,55870620,55616668,43046044,55739676,60068892,39625756,
  60064924,43050140,59933980,64128284,43189276,68453532,43058332,68322588,
  51557404,47367196,51426460,47236252,51545500,51418524,56005660,47879196,
  39498780,56001692,47875228,47240348,55739804,55612828,48010268,39629852,
  47244444,59934108,59807132,47379484,64001436,47383580,68195740,51565596,
  55624860,55739932,55612956,52204572,59950108,39633948,51569692,51438748,
  59934236,59807260,51573788,64128540,64001564,51577884,39388188,52462748,
  68322844,68195868,56398876,59954204,55763996,59823260,55633052,59934364,
  59807388,56529948,64148508,39769116,55768092,39515164,56525980,64017564,
  64128668,64001692,56661020,68342812,39900188,55772188,56657052,55641244,
  68322972,64152604,59962396,60720284,59831452,64128796,64001820,60855324]
private def E103 : List Nat := [
  68346908,39904284,59966492,60851356,59835548,68196124,39908380,64160796,
  69108892,64029852,68323228,68196252,51688476,51807516,47744284,51426588,
  47236380,51676572,51422620,55882780,47502364,56001820,47875356,55620892,
  47240476,55870876,55616924,60204060,60077084,60196124,48006428,47244572,
  60065180,64390428,48137500,64259484,68584732,48268572,68453788,55886876,
  51696668,56132892,52069660,51434780,55871004,55617052,60081180,51700764,
  60327196,52200732,59819292,60065308,52339740,51704860,52331804,64259612,
  44090396,68715804,68453916,60085276,55895068,56395036,59823388,60065436,
  59811484,64279580,43709468,64652572,56526108,64017692,64259740,64005788,
  55903260,43713564,56657180,68454044,64021788,59831580,64259868,68977948,
  60851484,64291868,56017948,56133020,51434908,56002076,55621148,60327324,
  52200860,51439004,60196380,59815452,64521628,52331932,64390684,52474908,
  48284700,68715932,52463004,51447196,68584988,48026652,47899676,60458396,
  56395164,59823516,55633308,60196508,59815580,47903772,64652700,56526236,
  55637404,64390812,48288796,47907868,55641500,64021916,59831708,64390940,
  60851612,64422940,65045916,52220956,60458524,56395292,55633436,60327580]
private def E104 : List Nat := [
  56542236,64652828,56526364,64017948,55637532,64521884,52483100,68847132,
  56657436,55641628,52356124,64783900,60720668,64022044,59831836,64522012,
  64014108,60867612,52487196,52233244,68978204,60851740,68716316,65046044,
  56550428,64784028,60720796,64022172,59831964,64653084,56681500,56427548,
  68978332,60851868,59836060,68847388,68875292,69109404,65046172,64030364,
  68847516,69133340,65070108,69006364,60879900,64816156,60752924,69109532,
  65046300,68220700,64030492,68978588,51688604,47498396,51811612,51557660,
  47367452,51680668,51553692,55882908,56005916,47879452,55751964,47371548,
  55874972,55747996,60200220,47375644,60069276,64394524,64263580,68457884,
  56140956,43570332,56136988,55756060,51565852,55875100,55748124,43574428,
  60331292,51569948,60069404,59942428,43959452,64136732,52470940,44090524,
  43582620,60085404,43832476,55895196,43705500,60069532,59942556,43709596,
  56530204,64263836,64136860,43713692,56661276,68458140,43967644,43840668,
  64263964,64136988,44098716,43844764,59966748,64291996,56137116,52073884,
  55756188,51565980,56006172,55752220,60331420,52204956,59950492,51570076,
  60200476,64525724,52336028,51574172,64394780,48284828,52467100,51578268]
private def E105 : List Nat := [
  48026780,60462492,56399260,59954588,55764380,60200604,59946652,48157852,
  64656796,56530332,64394908,64140956,56661404,68589212,68335260,64395036,
  64141084,48293020,60228764,60855708,59966876,64423068,64161180,56411292,
  52221084,60462620,56399388,55764508,60331676,59950748,64656924,56530460,
  55768604,64525980,52483228,56661532,55772700,68720284,64787996,60724764,
  59962908,64526108,60867740,52487324,60359836,52233372,60855836,59967004,
  65050140,64161308,60740764,56550556,64788124,60724892,59963036,64657180,
  60871836,56681628,60490908,56427676,68982428,60855964,59967132,68851484,
  65050268,64161436,68851612,68343708,64816284,60753052,69113628,65050396,
  64161564,68982684,56145180,56141212,52077980,55887260,51697052,56010268,
  55883292,51832092,47768860,60335516,52209052,51701148,60204572,60077596,
  52340124,64398876,48284956,47777052,52471196,51709340,68593180,48026908,
  56026396,56403356,60085660,55895452,60204700,60077724,48157980,47904028,
  64660892,55899548,64399004,47908124,48162076,48035100,60093852,64399132,
  48039196,60097948,52221212,60466716,56403484,60085788,55895580,60335772,
  60081820,56542492,52352284,64661020,56534556,55899676,64530076,56673564]
private def E106 : List Nat := [
  52483356,52102428,56665628,55903772,64792092,60728860,64284188,60093980,
  64530204,60867868,52487452,60740892,56550684,60486940,64792220,60728988,
  60094108,64661276,64280348,56681756,60491036,68986524,60860060,69133596,
  65070364,69006620,60880156,60753180,69117724,65054492,68482844,64292636,
  68986780,52094364,56407580,60216860,56026652,60339868,56542620,52352412,
  64665116,56538652,56030748,56673692,52483484,52102556,56669724,68605468,
  52356508,52229532,60225052,64534300,60867996,52487580,60360092,52233628,
  65058332,56550812,60225180,60872092,56681884,60491164,68605852,60880284,
  60753308,69121820,65058588,68613916,64423708,68990876,68609948,64677404,
  56550940,60487196,56423964,64800412,64546460,60356252,64669468,64542492,
  60872220,56682012,60491292,56428060,68994716,60868252,60360348,68863772,
  56686108,64685596,56559132,64554652,60880412,64816668,60753436,69125916,
  65062684,68744988,64554780,68994972,68741020,69133980,65070748,69007004,
  60880540,64816796,60753564,69130012,65066780,68876060,64685852,68999068,
  47498400,51557664,47367456,51680672,51553696,55882912,43693216,47502496,
  56005920,47879456,55874976,55748000,60069280,59942304,64263584,64136608]
private def E107 : List Nat := [
  68592800,47383840,68457888,68330912,55875104,55748128,43828384,60069408,
  59942432,64263712,64136736,68458016,68331040,60085408,43832480,43705504,
  55764256,60069536,59942560,43709600,64148768,64136864,68343072,68458144,
  68331168,64791712,43967648,60724512,64152864,64263968,64136992,44098720,
  60097696,68982048,68458272,68331296,65053856,44102816,68458400,68331424,
  56018080,56137120,52073888,55756192,51565984,56006176,55752224,60331424,
  52204960,59950496,51570080,60200480,59946528,48153760,64525728,52336032,
  51574176,64394784,64140832,68720032,52467104,68339104,51578272,68589088,
  68335136,60462496,56399264,59954592,55764384,60200608,59946656,64656800,
  56530336,64148896,55768480,64394912,64140960,68851104,56661408,68343200,
  55772576,68589216,68335264,48161952,60224672,64787872,60724640,64152992,
  59962784,64395040,64141088,68982176,60855712,68347296,59966880,68589344,
  68335392,68613280,69113248,65050016,68351392,64161184,68589472,68335520,
  52221088,60462624,56399392,59954720,55764512,60331680,64656928,56530464,
  64149024,55768608,64525984,64145056,52483232,68851232,56661536,68343328,
  55772704,68720288,64788000,60724768,64153120,59962912,64526112,64145184]
private def E108 : List Nat := [
  52487328,68982304,60855840,68347424,68720416,68339488,69113376,65050144,
  68351520,64161312,68720544,68339616,60740768,56550560,60486816,64788128,
  60724896,64153248,59963040,64657184,64149280,60490912,68982432,60855968,
  68347552,59967136,68851488,68343584,64685216,69113504,65050272,68351648,
  64161440,68851616,68343712,69133472,65070240,69006496,60880032,64816288,
  60753056,69113632,65050400,68351776,64161568,68982688,68347808,56141216,
  52077984,55887264,51697056,56010272,55883296,60335520,52209056,60081568,
  51701152,60204576,60077600,51705248,68724128,52471200,51709344,68593184,
  48026912,60466592,56403360,60085664,55895456,60204704,60077728,64660896,
  56534432,55899552,64399008,47908128,68855200,68474272,55903648,68593312,
  64795936,64791968,64284064,64399136,64272160,68986272,68593440,68466464,
  68593568,68466592,52221216,60466720,56403488,60085792,55895584,60335776,
  60081824,64661024,55899680,64530080,56673568,52483360,55903776,68724384,
  64792096,60728864,64530208,64276256,68986400,68478496,68724512,68470560,
  68724640,68470688,60740896,56423712,64792224,60728992,64284320,64661280,
  68998432,56681760,60491040,68986528,68855584,69129504,68875552,64685344]
private def E109 : List Nat := [
  56558880,68855712,69133600,65070368,69006624,60880160,64816416,60753184,
  69117728,65054496,68482848,64292640,68986784,68478880,52094368,56407584,
  56026656,60212896,56161696,56673696,52483488,52102560,52356512,60356000,
  52229536,64534304,64407328,52233632,68990496,68609568,52491680,52364704,
  64423456,68601760,64804256,60741024,56550816,56423840,64796320,60872096,
  56681888,56427936,60864160,68859680,65066400,68875680,56685984,64685472,
  64423584,68859808,69133728,65070496,60880288,64816544,60753312,69121824,
  65058592,68613920,64423712,68990880,68609952,64677408,56550944,56423968,
  60356256,64669472,64542496,60872224,68871712,56682016,60491296,56428064,
  68994720,60360352,68863776,69129760,65066528,56686112,64685600,56559136,
  68744864,68863904,68736928,69133856,65070624,69006880,60880416,64816672,
  60753440,69125920,65062688,68744992,64554784,68994976,68741024,69133984,
  65070752,69007008,60880544,64816800,60753568,69130016,65066784,68876064,
  64685856,68999072,68872096,47891748,47764772,56141220,52077988,55887268,
  51697060,56010276,55883300,52213028,60212516,48022820,47768868,60335524,
  52209060,60081572,51701156,60204580,60077604,48153892,51836196,47772964]
private def E110 : List Nat := [
  64529828,52340132,64275876,51705252,64398884,64271908,68601124,48284964,
  47777060,68724132,52471204,68470180,51709348,68593188,56407332,60216612,
  48026916,60466596,56403364,60085668,55895460,60204708,60077732,64664868,
  64410916,48157988,56030500,47904036,64660900,56534436,64279972,55899556,
  64399012,64272036,56669476,68605220,48289060,68855204,56665508,68474276,
  55903652,68593316,68466340,64795940,60732708,64415012,48162084,64791972,
  60728740,64284068,60093860,64399140,64272164,68990244,60863780,68609316,
  48293156,68986276,60859812,68478372,60097956,68593444,68466468,65058084,
  48297252,64423204,48170276,69117348,65054116,68482468,68593572,68466596,
  56411428,60347684,52221220,60466724,56403492,60085796,55895588,60335780,
  60081828,64661028,56534564,64530084,64276132,68863268,68855332,56665636,
  55903780,68724388,68470436,52356388,60355876,64792100,60728868,64530212,
  64276260,52487460,68986404,68724516,68470564,64554276,68724644,68470692,
  64804132,60740900,64677156,56550692,60486948,56423716,64792228,60728996,
  64284324,60094116,64661284,64280356,68998436,60871972,56681764,60491044,
  68986532,60860068,68478628,60098212,68855588,68474660,65066276,68875556]
private def E111 : List Nat := [
  56685860,56558884,65054372,68474788,69133604,65070372,69006628,60880164,
  64816420,60753188,69117732,65054500,68482852,64292644,68986788,68478884,
  60474788,56411556,60347812,52094372,56407588,60339876,60212900,56161700,
  52098468,64665124,56538660,64534180,68863396,56673700,52483492,56165796,
  68859428,68605476,68728484,68601508,64800164,60736932,64546212,52356516,
  52229540,64534308,64407332,60868004,68740516,52487588,52233636,60864036,
  68728612,68601636,65062308,68744612,52491684,64554404,52364708,68613668,
  64423460,68728740,64804260,60741028,64677284,56550820,60487076,56423844,
  64796324,60733092,60225188,64665380,64411428,68998564,60872100,68871588,
  56681892,60491172,56427940,60864164,60229284,68859684,68605732,69129636,
  65066404,68875684,56685988,56559012,69121700,65058468,64423588,68859812,
  68605860,69133732,65070500,69006756,60880292,64816548,60753316,69121828,
  65058596,68613924,64423716,68990884,68609956,64804388,60741156,64677412,
  56550948,60487204,56423972,60356260,64669476,68998692,60872228,68871716,
  56682020,60491300,56428068,60360356,68863780,65066532,56686116,64685604,
  56559140,68744868,64554660,68863908,68736932,69133860,65070628,60880420]
private def E112 : List Nat := [
  64816676,60753444,69125924,65062692,68744996,64554788,68994980,68741028,
  69133988,65070756,69007012,60880548,64816804,60753572,69130020,65066788,
  68876068,64685860,68999076,68872100,60474792,56411560,60347816,52221352,
  56157608,52094376,60470824,56407592,60216872,56026664,60339880,60212904,
  64669096,56542632,64542120,52352424,56161704,52098472,64665128,56538664,
  64411176,56030760,64534184,64407208,68863400,56673704,68736424,52483496,
  56165800,52102568,68859432,56669736,68605480,56034856,68728488,68601512,
  60736936,64546216,52356520,60356008,52229544,64796200,60732968,64415272,
  60225064,64534312,64407336,68994472,60868008,68740520,52487592,60360104,
  52233640,68990504,60864040,68609576,60229160,68728616,68601640,69125544,
  65062312,68744616,52491688,64554408,52364712,69121576,65058344,68613672,
  64423464,68728744,68601768,64804264,60741032,64677288,56550824,60487080,
  56423848,60733096,64415400,60225192,64665384,64411432,68998568,60872104,
  68871592,56681896,60491176,56427944,60864168,68609704,60229288,69129640,
  65066408,56685992,64685480,56559016,69121704,65058472,68613800,68859816,
  68605864,69133736,65070504,69006760,60880296,64816552,60753320,69121832]
private def E113 : List Nat := [
  65058600,68613928,64423720,68990888,68609960,60741160,64677416,56550952,
  60487208,56423976,64800424,60737192,64546472,60356264,64669480,68998696,
  60872232,68871720,56682024,60491304,56428072,68994728,60868264,68740776,
  60360360,69129768,65066536,68875816,56686120,64685608,56559144,65062568,
  68744872,64554664,68863912,68736936,69133864,65070632,69006888,60880424,
  64816680,60753448,69125928,65062696,68745000,64554792,68994984,68741032,
  69133992,65070760,69007016,60880552,64816808,60753576,69130024,65066792,
  68876072,64685864,68999080,68872104,64804396,60741164,64677420,56550956,
  60487212,56423980,64800428,60737196,64546476,60356268,64669484,64542508,
  68998700,60872236,68871724,56682028,60491308,56428076,68994732,60868268,
  68740780,60360364,68863788,69129772,65066540,68875820,56686124,56559148,
  69125804,64554668,68863916,68736940,69133868,65070636,69006892,60880428,
  64816684,60753452,69125932,65062700,64554796,68994988,68741036,69133996,
  65070764,69007020,60880556,64816812,60753580,69130028,65066796,68876076,
  64685868,68999084,68872108,69134000,65070768,69007024,60880560,64816816,
  60753584,69130032,65066800,68876080,64685872,68999088,68872112,1208925819614629980045322]
private def E114 : List Nat := [
  2417851639229259691622410,3626777458843889403199498,4835703278458519114776586,6044629098073148826353674,7253554917687778537930762,37221226796752619602636427105587527702,36556693928498576272866214966942859286,35892161060244532943096002828298190870,
  35227628191990489613325790689653522454,34563095323736446283555578551008854038,33898562455482402953785366412364185622,33234029587228359624015154273719517206,32569496718974316294244942135074848790,31904963850720272964474729996430180374,31240430982466229634704517857785511958,30575898114212186304934305719140843542,
  29911365245958142975164093580496175126,29246832377704099645393881441851506710,28582299509450056315623669303206838294,27917766641196012985853457164562169878,27253233772941969656083245025917501462,26588700904687926326313032887272833046,25924168036433882996542820748628164630,25259635168179839666772608609983496214,
  24595102299925796337002396471338827798,23930569431671753007232184332694159382,23266036563417709677461972194049490966,22601503695163666347691760055404822550,21936970826909623017921547916760154134,21272437958655579688151335778115485718,20607905090401536358381123639470817302,16616246761087958985973215697821597718,
  17280860758980416922461152423027245078,19274702752657790731924962598644187158,12628643903371625973763319933148692502,13293257901264083910251256658354339862,15287099894941457719715066833971281942,17945555886511289465666813734793871382,20604011878081121211618560635616460822,12628725033010040580481044519709671446,
  13957953028794956453456917970120966166,14622567026687414389944854695326613526,15287181024579872326432791420532260886,15951795022472330262920728145737908246,16616409020364788199408664870943555606,17945637016149704072384538321354850326,19274865011934619945360411771766145046,20604093007719535818336285222177439766,
  11299578166863539314222895655859355670,11964192164755997250710832381065003030,13293420160540913123686705831476297750,13958034158433371060174642556681945110,14622648156325828996662579281887592470,15287262154218286933150516007093239830,15951876152110744869638452732298887190,16616490150003202806126389457504534550,
  17281104147895660742614326182710181910,17945718145788118679102262907915829270,18610332143680576615590199633121476630,19274946141573034552078136358327123990,19939560139465492488566073083532771350,10635045298609495984452683517214687254,11299659296501953920940620242420334614,11964273294394411857428556967625981974,
  12628887292286869793916493692831629334,13293501290179327730404430418037276694,13958115288071785666892367143242924054,14622729285964243603380303868448571414,15287343283856701539868240593654218774,15951957281749159476356177318859866134,16616571279641617412844114044065513494,17281185277534075349332050769271160854,
  17945799275426533285819987494476808214,18610413273318991222307924219682455574,19275027271211449158795860944888102934,19939641269103907095283797670093750294,20604255266996365031771734395299397654,9970512430355452654682471378570018838,10635126428247910591170408103775666198,11299740426140368527658344828981313558,
  11964354424032826464146281554186960918,12628968421925284400634218279392608278,13293582419817742337122155004598255638,13958196417710200273610091729803902998,14622810415602658210098028455009550358,15287424413495116146585965180215197718,15952038411387574083073901905420845078,16616652409280032019561838630626492438,
  17281266407172489956049775355832139798,17945880405064947892537712081037787158,18610494402957405829025648806243434518,19275108400849863765513585531449081878,19939722398742321702001522256654729238,20604336396634779638489458981860376598,9305979562101409324912259239925350422,9970593559993867261400195965130997782,
  10635207557886325197888132690336645142,11299821555778783134376069415542292502,11964435553671241070864006140747939862,12629049551563699007351942865953587222,13293663549456156943839879591159234582,13958277547348614880327816316364881942,14622891545241072816815753041570529302,15287505543133530753303689766776176662,
  15952119541025988689791626491981824022,16616733538918446626279563217187471382,17281347536810904562767499942393118742,17945961534703362499255436667598766102,18610575532595820435743373392804413462,19275189530488278372231310118010060822,19939803528380736308719246843215708182,8641446693847365995142047101280682006,
  9306060691739823931629983826486329366,9970674689632281868117920551691976726,10635288687524739804605857276897624086,11299902685417197741093794002103271446,11964516683309655677581730727308918806,12629130681202113614069667452514566166,13293744679094571550557604177720213526,13958358676987029487045540902925860886,
  14622972674879487423533477628131508246,15287586672771945360021414353337155606,15952200670664403296509351078542802966,16616814668556861232997287803748450326,17281428666449319169485224528954097686,17946042664341777105973161254159745046,18610656662234235042461097979365392406,19275270660126692978949034704571039766]
private def E115 : List Nat := [
  19939884658019150915436971429776687126,7976913825593322665371834962636013590,8641527823485780601859771687841660950,9306141821378238538347708413047308310,9970755819270696474835645138252955670,10635369817163154411323581863458603030,11299983815055612347811518588664250390,11964597812948070284299455313869897750,
  12629211810840528220787392039075545110,13293825808732986157275328764281192470,13958439806625444093763265489486839830,14623053804517902030251202214692487190,15287667802410359966739138939898134550,15952281800302817903227075665103781910,16616895798195275839715012390309429270,17281509796087733776202949115515076630,
  17946123793980191712690885840720723990,18610737791872649649178822565926371350,19275351789765107585666759291132018710,7312380957339279335601622823991345174,7976994955231737272089559549196992534,8641608953124195208577496274402639894,9306222951016653145065432999608287254,9970836948909111081553369724813934614,
  10635450946801569018041306450019581974,11300064944694026954529243175225229334,11964678942586484891017179900430876694,12629292940478942827505116625636524054,13293906938371400763993053350842171414,13958520936263858700480990076047818774,14623134934156316636968926801253466134,15287748932048774573456863526459113494,
  15952362929941232509944800251664760854,16616976927833690446432736976870408214,17281590925726148382920673702076055574,17946204923618606319408610427281702934,18610818921511064255896547152487350294,19275432919403522192384483877692997654,19940046917295980128872420602898645014,7312462086977693942319347410552324118,
  7977076084870151878807284135757971478,8641690082762609815295220860963618838,9306304080655067751783157586169266198,9970918078547525688271094311374913558,10635532076439983624759031036580560918,11300146074332441561246967761786208278,11964760072224899497734904486991855638,12629374070117357434222841212197502998,
  13293988068009815370710777937403150358,13958602065902273307198714662608797718,14623216063794731243686651387814445078,15287830061687189180174588113020092438,15952444059579647116662524838225739798,16617058057472105053150461563431387158,17281672055364562989638398288637034518,17946286053257020926126335013842681878,
  18610900051149478862614271739048329238,19275514049041936799102208464253976598,19940128046934394735590145189459623958,7312543216616108549037071997113303062,7977157214508566485525008722318950422,8641771212401024422012945447524597782,9306385210293482358500882172730245142,9970999208185940294988818897935892502,
  10635613206078398231476755623141539862,11300227203970856167964692348347187222,11964841201863314104452629073552834582,12629455199755772040940565798758481942,13294069197648229977428502523964129302,13958683195540687913916439249169776662,14623297193433145850404375974375424022,15287911191325603786892312699581071382,
  15952525189218061723380249424786718742,16617139187110519659868186149992366102,17281753185002977596356122875198013462,17946367182895435532844059600403660822,18610981180787893469331996325609308182,5983396350469607282778923133262987286,6648010348362065219266859858468634646,7312624346254523155754796583674282006,
  7977238344146981092242733308879929366,8641852342039439028730670034085576726,9306466339931896965218606759291224086,9971080337824354901706543484496871446,10635694335716812838194480209702518806,11300308333609270774682416934908166166,11964922331501728711170353660113813526,12629536329394186647658290385319460886,
  13294150327286644584146227110525108246,13958764325179102520634163835730755606,14623378323071560457122100560936402966,15287992320964018393610037286142050326,15952606318856476330097974011347697686,16617220316748934266585910736553345046,17281834314641392203073847461758992406,17946448312533850139561784186964639766,
  18611062310426308076049720912170287126,5983477480108021889496647719823966230,6648091478000479825984584445029613590,7312705475892937762472521170235260950,7977319473785395698960457895440908310,8641933471677853635448394620646555670,9306547469570311571936331345852203030,9971161467462769508424268071057850390,
  10635775465355227444912204796263497750,11300389463247685381400141521469145110,11965003461140143317888078246674792470,12629617459032601254376014971880439830,13294231456925059190863951697086087190,13958845454817517127351888422291734550,14623459452709975063839825147497381910,15288073450602433000327761872703029270,
  15952687448494890936815698597908676630,16617301446387348873303635323114323990,17281915444279806809791572048319971350,17946529442172264746279508773525618710,18611143440064722682767445498731266070,5983558609746436496214372306384945174,6648172607638894432702309031590592534,7312786605531352369190245756796239894,
  7977400603423810305678182482001887254,8642014601316268242166119207207534614,9306628599208726178654055932413181974,9971242597101184115141992657618829334,10635856594993642051629929382824476694,11300470592886099988117866108030124054,11965084590778557924605802833235771414,12629698588671015861093739558441418774]
private def E116 : List Nat := [
  13294312586563473797581676283647066134,13958926584455931734069613008852713494,14623540582348389670557549734058360854,15288154580240847607045486459264008214,15952768578133305543533423184469655574,16617382576025763480021359909675302934,17281996573918221416509296634880950294,17946610571810679352997233360086597654,
  18611224569703137289485170085292245014,5319025741492393166444160167740276758,5983639739384851102932096892945924118,6648253737277309039420033618151571478,7312867735169766975907970343357218838,7977481733062224912395907068562866198,8642095730954682848883843793768513558,9306709728847140785371780518974160918,
  9971323726739598721859717244179808278,10635937724632056658347653969385455638,11300551722524514594835590694591102998,11965165720416972531323527419796750358,12629779718309430467811464145002397718,13294393716201888404299400870208045078,13959007714094346340787337595413692438,14623621711986804277275274320619339798,
  15288235709879262213763211045824987158,15952849707771720150251147771030634518,16617463705664178086739084496236281878,17282077703556636023227021221441929238,5319106871130807773161884754301255702,5983720869023265709649821479506903062,6648334866915723646137758204712550422,7312948864808181582625694929918197782,
  7977562862700639519113631655123845142,8642176860593097455601568380329492502,9306790858485555392089505105535139862,9971404856378013328577441830740787222,10636018854270471265065378555946434582,11300632852162929201553315281152081942,11965246850055387138041252006357729302,12629860847947845074529188731563376662,
  13294474845840303011017125456769024022,13959088843732760947505062181974671382,14623702841625218883992998907180318742,15288316839517676820480935632385966102,15952930837410134756968872357591613462,16617544835302592693456809082797260822,17282158833195050629944745808002908182,4654574002876764443391672615656587286,
  5319188000769222379879609340862234646,5983801998661680316367546066067882006,6648415996554138252855482791273529366,7313029994446596189343419516479176726,7977643992339054125831356241684824086,8642257990231512062319292966890471446,9306871988123969998807229692096118806,9971485986016427935295166417301766166,
  10636099983908885871783103142507413526,11300713981801343808271039867713060886,11965327979693801744758976592918708246,12629941977586259681246913318124355606,13294555975478717617734850043330002966,13959169973371175554222786768535650326,14623783971263633490710723493741297686,15288397969156091427198660218946945046,
  15953011967048549363686596944152592406,17282239962833465236662470394563887126,3990041134622721113621460477011918870,4654655132515179050109397202217566230,5319269130407636986597333927423213590,5983883128300094923085270652628860950,6648497126192552859573207377834508310,7313111124085010796061144103040155670,
  7977725121977468732549080828245803030,8642339119869926669037017553451450390,9306953117762384605524954278657097750,9971567115654842542012891003862745110,10636181113547300478500827729068392470,11300795111439758414988764454274039830,11965409109332216351476701179479687190,12630023107224674287964637904685334550,
  13294637105117132224452574629890981910,13959251103009590160940511355096629270,14623865100902048097428448080302276630,15288479098794506033916384805507923990,15953093096686963970404321530713571350,3990122264261135720339185063572897814,4654736262153593656827121788778545174,5319350260046051593315058513984192534,
  5983964257938509529802995239189839894,6648578255830967466290931964395487254,7313192253723425402778868689601134614,7977806251615883339266805414806781974,8642420249508341275754742140012429334,9307034247400799212242678865218076694,9971648245293257148730615590423724054,10636262243185715085218552315629371414,
  11300876241078173021706489040835018774,11965490238970630958194425766040666134,12630104236863088894682362491246313494,13294718234755546831170299216451960854,13959332232648004767658235941657608214,14623946230540462704146172666863255574,15288560228432920640634109392068902934,3325589396007092390568972924928229398,
  3990203393899550327056909650133876758,4654817391792008263544846375339524118,5319431389684466200032783100545171478,5984045387576924136520719825750818838,6648659385469382073008656550956466198,7313273383361840009496593276162113558,7977887381254297945984530001367760918,8642501379146755882472466726573408278,
  9307115377039213818960403451779055638,9971729374931671755448340176984702998,10636343372824129691936276902190350358,11300957370716587628424213627395997718,11965571368609045564912150352601645078,12630185366501503501400087077807292438,13294799364393961437888023803012939798,13959413362286419374375960528218587158,
  14624027360178877310863897253424234518,15288641358071335247351833978629881878,3990284523537964933774634236694855702,4654898521430422870262570961900503062,5319512519322880806750507687106150422,5984126517215338743238444412311797782,6648740515107796679726381137517445142,7313354513000254616214317862723092502]
private def E117 : List Nat := [
  7977968510892712552702254587928739862,8642582508785170489190191313134387222,9307196506677628425678128038340034582,9971810504570086362166064763545681942,10636424502462544298654001488751329302,11301038500355002235141938213956976662,11965652498247460171629874939162624022,12630266496139918108117811664368271382,
  13294880494032376044605748389573918742,14624108489817291917581621839985213462,15953336485602207790557495290396508182,3325751655283921604004422098050187286,3990365653176379540492358823255834646,4654979651068837476980295548461482006,5319593648961295413468232273667129366,5984207646853753349956168998872776726,
  6648821644746211286444105724078424086,7313435642638669222932042449284071446,7978049640531127159419979174489718806,8642663638423585095907915899695366166,9307277636316043032395852624901013526,9971891634208500968883789350106660886,10636505632100958905371726075312308246,11301119629993416841859662800517955606,
  11965733627885874778347599525723602966,12630347625778332714835536250929250326,13294961623670790651323472976134897686,13959575621563248587811409701340545046,14624189619455706524299346426546192406,3990446782814794147210083409816813590,5319674778599710020185956860228108310,6648902774384625893161830310639403030,
  7313516772277083829649767035845050390,7978130770169541766137703761050697750,8642744768061999702625640486256345110,9307358765954457639113577211461992470,9971972763846915575601513936667639830,10636586761739373512089450661873287190,11301200759631831448577387387078934550,11965814757524289385065324112284581910,
  12630428755416747321553260837490229270,3323480530570055587448989506575859730,3988175658100928130582593224304558098,5317565913162673216849800659761954834,5982261040693545759983404377490653202,6646956168224418303117008095219351570,7311651295755290846250611812948049938,7976346423286163389384215530676748306,
  9305736678347908475651422966134145042,9305736678347908475651422957007339534,3987770009908855113369280628840824854,6646226001478686859321027529663414294,7310839999371144795808964254869061654,7975453997263602732296900980074709014,1994009145869895910623195039784861718,2658623143762353847111131764990509078,
  3323237141654811783599068490196156438,3987851139547269720087005215401803798,4652465137439727656574941940607451158,5317079135332185593062878665813098518,5981693133224643529550815391018745878,6646307131117101466038752116224393238,7310921129009559402526688841430040598,7975535126902017339014625566635687958,
  11298605116364307021454309192663924758,1329476277615852580852982901140193302,1994090275508310517340919626345840662,2658704273400768453828856351551488022,3323318271293226390316793076757135382,3987932269185684326804729801962782742,4652546267078142263292666527168430102,5317160264970600199780603252374077462,
  5981774262863058136268539977579724822,6646388260755516072756476702785372182,7311002258647974009244413427991019542,7975616256540431945732350153196666902,8640230254432889882220286878402314262,9304844252325347818708223603607961622,1329557407254267187570707487701172246,1994171405146725124058644212906819606,
  2658785403039183060546580938112466966,3323399400931640997034517663318114326,3988013398824098933522454388523761686,4652627396716556870010391113729409046,5317241394609014806498327838935056406,5981855392501472742986264564140703766,6646469390393930679474201289346351126,7311083388286388615962138014551998486,
  7975697386178846552450074739757645846,8640311384071304488938011464963293206,9304925381963762425425948190168940566,9969539379856220361913884915374587926,10634153377748678298401821640580235286,665024539000223857800495349056503830,1329638536892681794288432074262151190,1994252534785139730776368799467798550,
  2658866532677597667264305524673445910,3323480530570055603752242249879093270,3988094528462513540240178975084740630,4652708526354971476728115700290387990,5317322524247429413216052425496035350,5981936522139887349703989150701682710,6646550520032345286191925875907330070,7311164517924803222679862601112977430,
  7975778515817261159167799326318624790,8640392513709719095655736051524272150,9305006511602177032143672776729919510,9969620509494634968631609501935566870,10634234507387092905119546227141214230,11298848505279550841607482952346861590,665105668638638464518219935617482774,1329719666531096401006156660823130134,
  1994333664423554337494093386028777494,2658947662316012273982030111234424854,3323561660208470210469966836440072214,3988175658100928146957903561645719574,4652789655993386083445840286851366934,5317403653885844019933777012057014294,5982017651778301956421713737262661654,6646631649670759892909650462468309014,
  7311245647563217829397587187673956374,7975859645455675765885523912879603734,8640473643348133702373460638085251094,9305087641240591638861397363290898454,9969701639133049575349334088496545814,10634315637025507511837270813702193174,11298929634917965448325207538907840534,665186798277053071235944522178461718]
private def E118 : List Nat := [
  1329800796169511007723881247384109078,1994414794061968944211817972589756438,2659028791954426880699754697795403798,3323642789846884817187691423001051158,3988256787739342753675628148206698518,4652870785631800690163564873412345878,5317484783524258626651501598617993238,5982098781416716563139438323823640598,
  6646712779309174499627375049029287958,7311326777201632436115311774234935318,7975940775094090372603248499440582678,8640554772986548309091185224646230038,9305168770879006245579121949851877398,9969782768771464182067058675057524758,10634396766663922118554995400263172118,11299010764556380055042932125468819478,
  665267927915467677953669108739440662,1329881925807925614441605833945088022,1994495923700383550929542559150735382,2659109921592841487417479284356382742,3323723919485299423905416009562030102,3988337917377757360393352734767677462,4652951915270215296881289459973324822,5317565913162673233369226185178972182,
  5982179911055131169857162910384619542,6646793908947589106345099635590266902,7311407906840047042833036360795914262,7976021904732504979320973086001561622,8640635902624962915808909811207208982,9305249900517420852296846536412856342,9969863898409878788784783261618503702,10634477896302336725272719986824151062,
  11299091894194794661760656712029798422,665349057553882284671393695300419606,1329963055446340221159330420506066966,1994577053338798157647267145711714326,2659191051231256094135203870917361686,3323805049123714030623140596123009046,3988419047016171967111077321328656406,4653033044908629903599014046534303766,
  5317647042801087840086950771739951126,5982261040693545776574887496945598486,6646875038586003713062824222151245846,7311489036478461649550760947356893206,7976103034370919586038697672562540566,8640717032263377522526634397768187926,9305331030155835459014571122973835286,9969945028048293395502507848179482646,
  665430187192296891389118281861398550,1330044185084754827877055007067045910,1994658182977212764364991732272693270,2659272180869670700852928457478340630,3323886178762128637340865182683987990,3988500176654586573828801907889635350,4653114174547044510316738633095282710,5317728172439502446804675358300930070,
  5982342170331960383292612083506577430,6646956168224418319780548808712224790,7311570166116876256268485533917872150,7976184164009334192756422259123519510,8640798161901792129244358984329166870,9305412159794250065732295709534814230,9970026157686708002220232434740461590,10634640155579165938708169159946108950,
  11299254153471623875196105885151756310,665511316830711498106842868422377494,1330125314723169434594779593628024854,1994739312615627371082716318833672214,2659353310508085307570653044039319574,3323967308400543244058589769244966934,3988581306293001180546526494450614294,4653195304185459117034463219656261654,
  5317809302077917053522399944861909014,5982423299970374990010336670067556374,6647037297862832926498273395273203734,7311651295755290862986210120478851094,7976265293647748799474146845684498454,8640879291540206735962083570890145814,9305493289432664672450020296095793174,9970107287325122608937957021301440534,
  10634721285217580545425893746507087894,11299335283110038481913830471712735254,665592446469126104824567454983356438,1330206444361584041312504180189003798,1994820442254041977800440905394651158,2659434440146499914288377630600298518,3324048438038957850776314355805945878,3988662435931415787264251081011593238,
  4653276433823873723752187806217240598,5317890431716331660240124531422887958,5982504429608789596728061256628535318,6647118427501247533215997981834182678,7311732425393705469703934707039830038,7976346423286163406191871432245477398,8640960421178621342679808157451124758,9305574419071079279167744882656772118,
  9970188416963537215655681607862419478,10634802414855995152143618333068066838,11299416412748453088631555058273714198,665673576107540711542292041544335382,1330287573999998648030228766749982742,1994901571892456584518165491955630102,2659515569784914521006102217161277462,3324129567677372457494038942366924822,
  3988743565569830393981975667572572182,4653357563462288330469912392778219542,5317971561354746266957849117983866902,5982585559247204203445785843189514262,6647199557139662139933722568395161622,7311813555032120076421659293600808982,7976427552924578012909596018806456342,8641041550817035949397532744012103702,
  9305655548709493885885469469217751062,9970269546601951822373406194423398422,10634883544494409758861342919629045782,11299497542386867695349279644834693142,665754705745955318260016628105314326,1330368703638413254747953353310961686,1994982701530871191235890078516609046,2659596699423329127723826803722256406,
  3324210697315787064211763528927903766,3988824695208245000699700254133551126,4653438693100702937187636979339198486,5318052690993160873675573704544845846,5982666688885618810163510429750493206,6647280686778076746651447154956140566,7311894684670534683139383880161787926,7976508682562992619627320605367435286]
private def E119 : List Nat := [
  8641122680455450556115257330573082646,9305736678347908492603194055778730006,9970350676240366429091130780984377366,1330449833276827861465677939871940630,1995063831169285797953614665077587990,2659677829061743734441551390283235350,3324291826954201670929488115488882710,3988905824846659607417424840694530070,
  4653519822739117543905361565900177430,5318133820631575480393298291105824790,5982747818524033416881235016311472150,6647361816416491353369171741517119510,7311975814308949289857108466722766870,7976589812201407226345045191928414230,8641203810093865162832981917134061590,9305817807986323099320918642339708950,
  9970431805878781035808855367545356310,10635045803771238972296792092751003670,1330530962915242468183402526432919574,1995144960807700404671339251638566934,2659758958700158341159275976844214294,3324372956592616277647212702049861654,3988986954485074214135149427255509014,4653600952377532150623086152461156374,
  5318214950269990087111022877666803734,5982828948162448023598959602872451094,6647442946054905960086896328078098454,7312056943947363896574833053283745814,7976670941839821833062769778489393174,8641284939732279769550706503695040534,9305898937624737706038643228900687894,1330612092553657074901127112993898518,
  1995226090446115011389063838199545878,2659840088338572947877000563405193238,3324454086231030884364937288610840598,3989068084123488820852874013816487958,4653682082015946757340810739022135318,5318296079908404693828747464227782678,5982910077800862630316684189433430038,6647524075693320566804620914639077398,
  7312138073585778503292557639844724758,7976752071478236439780494365050372118,8641366069370694376268431090256019478,664700277979197064140793520949624850,1329395405510069607274397238678323218,1994090533040942150408000956407021586,2658785660571814693541604674135719954,3323480788102687236675208391864418322,
  3988175915633559779808812109593116690,4652871043164432322942415827321815058,5317566170695304866076019545050513426,1329395405510069607274397233846485006,3323480788102687236675208387032580110,3988175915633559779808812104761278478,4652871043164432322942415822489976846,5982261298226177409209623257947373582,
  664700277979197081993174589200498710,1329314275871655018481111314406146070,1993928273764112954969048039611793430,2658542271656570891456984764817440790,3323156269549028827944921490023088150,3987770267441486764432858215228735510,4652384265333944700920794940434382870,5316998263226402637408731665640030230,
  664781407617611688710899175761477654,1329395405510069625198835900967125014,1994009403402527561686772626172772374,2658623401294985498174709351378419734,3323237399187443434662646076584067094,3987851397079901371150582801789714454,4652465394972359307638519526995361814,5317079392864817244126456252201009174,
  664862537256026295428623762322456598,1329476535148484231916560487528103958,1994090533040942168404497212733751318,2658704530933400104892433937939398678,3323318528825858041380370663145046038,3987932526718315977868307388350693398,4652546524610773914356244113556340758,5317160522503231850844180838761988118,
  664943666894440902146348348883435542,1329557664786898838634285074089082902,1994171662679356775122221799294730262,2658785660571814711610158524500377622,3323399658464272648098095249706024982,3988013656356730584586031974911672342,4652627654249188521073968700117319702,5317241652141646457561905425322967062,
  665024796532855508864072935444414486,1329638794425313445352009660650061846,1994252792317771381839946385855709206,2658866790210229318327883111061356566,3323480788102687254815819836267003926,3988094785995145191303756561472651286,4652708783887603127791693286678298646,5317322781780061064279630011883946006,
  665105926171270115581797522005393430,1329719924063728052069734247211040790,1994333921956185988557670972416688150,2658947919848643925045607697622335510,3323561917741101861533544422827982870,3988175915633559798021481148033630230,4652789913526017734509417873239277590,5317403911418475670997354598444924950,
  665187055809684722299522108566372374,1329801053702142658787458833772019734,1994415051594600595275395558977667094,2659029049487058531763332284183314454,3323643047379516468251269009388961814,3988257045271974404739205734594609174,4652871043164432341227142459800256534,5317485041056890277715079185005903894,
  665268185448099329017246695127351318,1329882183340557265505183420332998678,1994496181233015201993120145538646038,2659110179125473138481056870744293398,3323724177017931074968993595949940758,3988338174910389011456930321155588118,4652952172802846947944867046361235478,5317566170695304884432803771566882838,
  665349315086513935734971281688330262,1329963312978971872222908006893977622,1994577310871429808710844732099624982,2659191308763887745198781457305272342,3323805306656345681686718182510919702,3988419304548803618174654907716567062,4653033302441261554662591632922214422,5317647300333719491150528358127861782]
private def E120 : List Nat := [
  664700396841992574470862962887294994,1329395524372865117604466680615993362,1994090651903737660738070398344691730,2658785779434610203871674116073390098,664700396841992574470862960739811342,1329395524372865117604466678468509710,1994090651903737660738070396197208078,2658785779434610203871674113925906446,
  664700396841992593259931183664431126,1329314394734450529747867908870078486,1993928392626908466235804634075725846,2658542390519366402723741359281373206,664781526480407199977655770225410070,1329395524372865136465592495431057430,1994009522265323072953529220636704790,2658623520157781009441465945842352150,
  664862656118821806695380356786389014,1329476654011279743183317081992036374,1994090651903737679671253807197683734,2658704649796195616159190532403331094,664943785757236413413104943347367958,1329557783649694349901041668553015318,1994171781542152286388978393758662678,2658785779434610222876915118964310038,
  664700456272785866726085971222265874,1329395583803658409859689688950964242,664700456272785866726085970148524046,1329395583803658409859689687877222414,664700456272785885947473369021644822,1329314454165243822435410094227292182,664781585911200492665197955582623766,1329395583803658429153134680788271126,
  664696474572840271277681769306980370,664696474572840271277681768770109454,664696474572840290713449745803739158,664696454763381791072359315404816402,664696454763381791072359314867945486,664696454763381810436069697863647254,664700495891702827136695694654504978,1329395623422575370270299412383203346,
  664700495891702827136695693580763150,1329395623422575370270299411309461518,664700495891702846214003088750116886,1329314493784160782701939813955764246,664781625530117452931727675311095830,1329395623422575389419664400516743190,664696434953923310867072045874741266,664696434953923310867072045337870350,
  664696434953923330446920026075267094,664696415144464830661749591972577298,664696415144464830661749591435706382,664696415144464850169539978135175190,664700565221180730396374842671693842,1329395692752053273529978560400392210,1994090820282925816663582278129090578,2658785947813798359797185995857788946,
  664700565221180730396374839987339278,1329395692752053273529978557716037646,1994090820282925816663582275444736014,2658785947813798359797185993173434382,3323481075344670902930789710902132750,664700565221180748861298238950572054,1329314563113638685349234964156219414,1993928561006096621837171689361866774,
  2658542558898554558325108414567514134,664781694859595355579022825511550998,1329395692752053292066959550717198358,1994009690644511228554896275922845718,2658623688536969165042833001128493078,664862824498009962296747412072529942,1329476822390467898784684137278177302,1994090820282925835272620862483824662,
  2658704818175383771760557587689472022,664943954136424569014471998633508886,1329557952028882505502408723839156246,1994171949921340441990345449044803606,2658785947813798378478282174250450966,665025083774839175732196585194487830,1329639081667297112220133310400135190,1994253079559755048708070035605782550,
  2658867077452212985196006760811429910,664700624653182948471326829390659602,1329395752184055491604930547119357970,664700624653182948471326828316917774,1329395752184055491604930546045616142,664700624653182968305203776512426006,1329314622545640904793140501718073366,664781754291597575022928363073404950,
  1329395752184055511510865088279052310,664696395335006350456501904861102098,664696395335006350456501904324231182,664696395335006370504649479517470742,664696375525547870251179450958938130,664696375525547870251179450422067214,664696375525547890227269431577378838,664700674175620223164974354506252306,
  1329395801706492766298578072234950674,664700674175620223164974352895639566,1329395801706492766298578070624337934,1994090929237365309432181788353036302,664700674175620242818751296461438998,1329314672068078179306688021667086358,664781803814034849536475883022417942,1329395801706492786024412608228065302,
  664862933452449456254200469583396886,1329476931344907392742137194789044246,664696355716089390045896579475374098,664696355716089390045896578938503182,664696355716089410274148556807962646,664696336439767196290621193572122642,664696336439767196290621429526888462,1329391463970639739424225147255586830,
  664696336439767216410791414385967126,664777466078181823128516000946946070,664696326001901669737934888854683666,664696326001901669737934888317812750,664696326001901690038222469992644630,664700802929846789581530686101192722,1329395930460719332715134403829891090,1994091057991591875848738121558589458,
  2658786185522464418982341839287287826,3323481313053336962115945557015986194,3988176440584209505249549274744684562,4652871568115082048383152992473382930,5317566695645954591516756710202081298,664700802929846789581530681269354510,1329395930460719332715134398998052878,1994091057991591875848738116726751246]
private def E121 : List Nat := [
  2658786185522464418982341834455449614,3323481313053336962115945552184147982,3988176440584209505249549269912846350,4652871568115082048383152987641544718,5317566695645954591516756705370243086,664700802929846806821730068285456406,1329314800822304743309666793491103766,1993928798714762679797603518696751126,
  2658542796607220616285540243902398486,3323156794499678552773476969108045846,3987770792392136489261413694313693206,4652384790284594425749350419519340566,5316998788177052362237287144724987926,664781932568261413539454654846435350,1329395930460719350027391380052082710,1994009928353177286515328105257730070,
  2658623926245635223003264830463377430,3323237924138093159491201555669024790,3987851922030551095979138280874672150,4652465919923009032467075006080319510,5317079917815466968955011731285966870,664863062206676020257179241407414294,1329477060099133956745115966613061654,1994091057991591893233052691818709014,
  2658705055884049829720989417024356374,3323319053776507766208926142230003734,3987933051668965702696862867435651094,4652547049561423639184799592641298454,5317161047453881575672736317846945814,664944191845090626974903827968393238,1329558189737548563462840553174040598,1994172187630006499950777278379687958,
  2658786185522464436438714003585335318,3323400183414922372926650728790982678,3988014181307380309414587453996630038,4652628179199838245902524179202277398,5317242177092296182390460904407924758,665025321483505233692628414529372182,1329639319375963170180565139735019542,1994253317268421106668501864940666902,
  2658867315160879043156438590146314262,3323481313053336979644375315351961622,3988095310945794916132312040557608982,4652709308838252852620248765763256342,5317323306730710789108185490968903702,665106451121919840410353001090351126,1329720449014377776898289726295998486,1994334446906835713386226451501645846,
  2658948444799293649874163176707293206,3323562442691751586362099901912940566,3988176440584209522850036627118587926,4652790438476667459337973352324235286,5317404436369125395825910077529882646,665187580760334447128077587651330070,1329801578652792383616014312856977430,1994415576545250320103951038062624790,
  2659029574437708256591887763268272150,3323643572330166193079824488473919510,3988257570222624129567761213679566870,4652871568115082066055697938885214230,5317485566007540002543634664090861590,665268710398749053845802174212309014,1329882708291206990333738899417956374,1994496706183664926821675624623603734,
  2659110704076122863309612349829251094,3323724701968580799797549075034898454,3988338699861038736285485800240545814,4652952697753496672773422525446193174,5317566695645954609261359250651840534,665349840037163660563526760773287958,1329963837929621597051463485978935318,1994577835822079533539400211184582678,
  2659191833714537470027336936390230038,3323805831606995406515273661595877398,3988419829499453343003210386801524758,4653033827391911279491147112007172118,5317647825284369215979083837212819478,664700921792642299911907991294640146,1329396049323514843045511709023338514,1994091176854387386179115426752036882,
  2658786304385259929312719144480735250,664700921792642299911907989147156494,1329396049323514843045511706875854862,1994091176854387386179115424604553230,2658786304385259929312719142333251598,664700921792642320610502454076866582,1329314919685100257098439179282513942,1993928917577558193586375904488161302,
  2658542915470016130074312629693808662,664782051431056927328227040637845526,1329396049323514863816163765843492886,1994010047215972800304100491049140246,2658624045108430736792037216254787606,664863181069471534045951627198824470,1329477178961929470533888352404471830,1994091176854387407021825077610119190,
  2658705174746845343509761802815766550,664944310707886140763676213759803414,1329558308600344077251612938965450774,1994172306492802013739549664171098134,2658786304385259950227486389376745494,664700981223435592167130999629611026,1329396108754308135300734717358309394,664700981223435592167130998555869198,
  1329396108754308135300734716284567566,664700981223435613298044639434080278,1329314979115893549785981364639727638,664782110861850220015769225995059222,1329396108754308156503705951200706582,664696306192443189532748774394363922,664696306192443189532748773857493006,664696306192443210877735129640435734,
  664696286382984709327426320492199954,664696286382984709327426319955329038,664696286382984730600355081700343830,664701020842352552577740723061850130,1329396148373225095711344440790548498,664701020842352552577740721988108302,1329396148373225095711344439716806670,664701020842352573564574359162552342,
  1329315018734810510052511084368199702,664782150480767180282298945723531286,1329396148373225116770235670929178646,664696266573526229122139050962124818,664696266573526229122139050425253902,664696266573526250611205409911963670,664696246764067748916816597059960850,664696246764067748916816596523089934]
private def E122 : List Nat := [
  664696246764067770333825361971871766,664701090171830455837419871079038994,1329396217702702998971023588807737362,1994091345233575542104627306536435730,2658786472764448085238231024265134098,664701090171830455837419868394684430,1329396217702702998971023586123382798,1994091345233575542104627303852081166,
  2658786472764448085238231021580779534,3323481600295320628371834739309477902,664701090171830476211869509363007510,1329315088064288412699806234568654870,1993929085956746349187742959774302230,2658543083849204285675679684979949590,664782219810245082929594095923986454,1329396217702703019417530821129633814,
  1994010215595160955905467546335281174,2658624213487618892393404271540928534,664863349448659689647318682484965398,1329477347341117626135255407690612758,1994091345233575562623192132896260118,2658705343126033499111128858101907478,664944479087074296365043269045944342,1329558476979532232852979994251591702,
  1994172474871990169340916719457239062,2658786472764448105828853444662886422,665025608725488903082767855606923286,1329639606617946839570704580812570646,1994253604510404776058641306018218006,2658867602402862712546578031223865366,664701149603832673912371857798004754,1329396277134705217045975575526703122,
  664701149603832673912371856724262926,1329396277134705217045975574452961294,664701149603832695655775046924861462,1329315147496290632143711772130508822,664782279242247302373499633485840406,1329396277134705238861436358691487766,664696226954609268711568909948485650,664696226954609268711568909411614734,
  664696226954609290668934863354167318,664696207145150788506246456046321682,664696207145150788506246455509450766,664696207145150810391554815414075414,664701199126269948606019382913597458,1329396326657142491739623100642295826,664701199126269948606019381302984718,1329396326657142491739623099031683086,
  1994091454188015034873226816760381454,664701199126269970169322566873874454,1329315197018727906657259292079521814,664782328764684576887047153434853398,1329396326657142513374983878640500758,664863458403099183604771739995832342,1329477456295557120092708465201479702,664696187335692308300963584562757650,
  664696187335692308300963584025886734,664696187335692330438433940644659222,664696168143994921918712240888938514,664696168143994921918712514424668174,1329391295674867465052316232153366542,664696168143994943948100878033059862,664777297782409550665825464594038806,664696157621504587993001893942067218,
  664696157621504587993001893405196302,664696157621504610202507853829341206,9970433192540874633156833187794583566,7310841386033238408956556929375764502,6646308517779195079186344790731096086,7975536513564110952162218241142390806,8640150511456568888650154966348038166,9304764509349026825138091691553685526,
  5981775649525151749416132652086427670,7311003645310067622392006102497722390,7975617643202525558879942827703369750,8640231641094983495367879552909017110,9304845638987441431855816278114664470,5981856779163566356133857238647406614,6646470777056024292621793963853053974,7311084774948482229109730689058701334,
  7975698772840940165597667414264348694,8640312770733398102085604139469996054,9304926768625856038573540864675643414,9969540766518313975061477589881290774,4652709913017065089875708374797090838,5317323910909523026363645100002738198,5981937908801980962851581825208385558,6646551906694438899339518550414032918,
  7311165904586896835827455275619680278,7975779902479354772315392000825327638,8640393900371812708803328726030974998,9305007898264270645291265451236622358,9969621896156728581779202176442269718,10634235894049186518267138901647917078,11298849891941644454755075626853564438,4652791042655479696593432961358069782,
  5317405040547937633081369686563717142,5982019038440395569569306411769364502,6646633036332853506057243136975011862,7311247034225311442545179862180659222,7975861032117769379033116587386306582,8640475030010227315521053312591953942,9305089027902685252008990037797601302,9969703025795143188496926763003248662,
  10634317023687601124984863488208896022,11298931021580059061472800213414543382,2659030178616520493847347372302106646,3988258174401436366823220822713401366,4652872172293894303311157547919048726,5317486170186352239799094273124696086,5982100168078810176287030998330343446,6646714165971268112774967723535990806,
  7311328163863726049262904448741638166,7975942161756183985750841173947285526,8640556159648641922238777899152932886,9305170157541099858726714624358580246,9969784155433557795214651349564227606,10634398153326015731702588074769874966,11299012151218473668190524799975522326,1994497310362477164077135233657438230,
  2659111308254935100565071958863085590,3323725306147393037053008684068732950,3988339304039850973540945409274380310,4652953301932308910028882134480027670,5317567299824766846516818859685675030,5982181297717224783004755584891322390,6646795295609682719492692310096969750,7311409293502140655980629035302617110]
private def E123 : List Nat := [
  7976023291394598592468565760508264470,8640637289287056528956502485713911830,9305251287179514465444439210919559190,9969865285071972401932375936125206550,10634479282964430338420312661330853910,11299093280856888274908249386536501270,1329964442108433834306923095012769814,1994578440000891770794859820218417174,
  2659192437893349707282796545424064534,3323806435785807643770733270629711894,3988420433678265580258669995835359254,4653034431570723516746606721041006614,5317648429463181453234543446246653974,5982262427355639389722480171452301334,6646876425248097326210416896657948694,7311490423140555262698353621863596054,
  7976104421033013199186290347069243414,8640718418925471135674227072274890774,9305332416817929072162163797480538134,9969946414710387008650100522686185494,10634560412602844945138037247891832854,11299174410495302881625973973097480214,1330045571746848441024647681573748758,1994659569639306377512584406779396118,
  2659273567531764314000521131985043478,3323887565424222250488457857190690838,3988501563316680186976394582396338198,4653115561209138123464331307601985558,5317729559101596059952268032807632918,5982343556994053996440204758013280278,6646957554886511932928141483218927638,7311571552778969869416078208424574998,
  7976185550671427805904014933630222358,8640799548563885742391951658835869718,9305413546456343678879888384041517078,9970027544348801615367825109247164438,10634641542241259551855761834452811798,11299255540133717488343698559658459158,1330126701385263047742372268134727702,1994740699277720984230308993340375062,
  2659354697170178920718245718546022422,3323968695062636857206182443751669782,3988582692955094793694119168957317142,4653196690847552730182055894162964502,5317810688740010666669992619368611862,5982424686632468603157929344574259222,6647038684524926539645866069779906582,7311652682417384476133802794985553942,
  7976266680309842412621739520191201302,8640880678202300349109676245396848662,9305494676094758285597612970602496022,9970108673987216222085549695808143382,10634722671879674158573486421013790742,11299336669772132095061423146219438102,1330207831023677654460096854695706646,1994821828916135590948033579901354006,
  2659435826808593527435970305107001366,3324049824701051463923907030312648726,3988663822593509400411843755518296086,4653277820485967336899780480723943446,5317891818378425273387717205929590806,5982505816270883209875653931135238166,6647119814163341146363590656340885526,7311733812055799082851527381546532886,
  7976347809948257019339464106752180246,8640961807840714955827400831957827606,9305575805733172892315337557163474966,9970189803625630828803274282369122326,10634803801518088765291211007574769686,11299417799410546701779147732780417046,665674962769634324689884716051038230,1330288960662092261177821441256685590,
  1994902958554550197665758166462332950,2659516956447008134153694891667980310,3324130954339466070641631616873627670,3988744952231924007129568342079275030,4653358950124381943617505067284922390,5317972948016839880105441792490569750,5982586945909297816593378517696217110,6647200943801755753081315242901864470,
  7311814941694213689569251968107511830,7976428939586671626057188693313159190,8641042937479129562545125418518806550,9305656935371587499033062143724453910,9970270933264045435520998868930101270,10634884931156503372008935594135748630,11299498929048961308496872319341395990,1330370090300506867895546027817664534,
  1994984088192964804383482753023311894,2659598086085422740871419478228959254,3324212083977880677359356203434606614,3988826081870338613847292928640253974,4653440079762796550335229653845901334,5318054077655254486823166379051548694,5982668075547712423311103104257196054,6647282073440170359799039829462843414,
  7311896071332628296286976554668490774,7976510069225086232774913279874138134,8641124067117544169262850005079785494,9305738065010002105750786730285432854,9970352062902460042238723455491080214,10634966060794917978726660180696727574,11299580058687375915214596905902374934,665837222046463538125333889172996118,
  1330451219938921474613270614378643478,1995065217831379411101207339584290838,2659679215723837347589144064789938198,3324293213616295284077080789995585558,3988907211508753220565017515201232918,4653521209401211157052954240406880278,5318135207293669093540890965612527638,5982749205186127030028827690818174998,
  6647363203078584966516764416023822358,7311977200971042903004701141229469718,7976591198863500839492637866435117078,8641205196755958775980574591640764438,9305819194648416712468511316846411798,9970433192540874648956448042052059158,10635047190433332585444384767257706518,11299661188325790521932321492463353878,
  665918351684878144843058475733975062,1330532349577336081330995200939622422,1995146347469794017818931926145269782,2659760345362251954306868651350917142,3324374343254709890794805376556564502,3988988341147167827282742101762211862,4653602339039625763770678826967859222,5318216336932083700258615552173506582]
private def E124 : List Nat := [
  5982830334824541636746552277379153942,6647444332716999573234489002584801302,7312058330609457509722425727790448662,7976672328501915446210362452996096022,8641286326394373382698299178201743382,9305900324286831319186235903407390742,9970514322179289255674172628613038102,10635128320071747192162109353818685462,
  11299742317964205128650046079024332822,1995227477108208624536656512706248726,2659841475000666561024593237911896086,3324455472893124497512529963117543446,3989069470785582434000466688323190806,4653683468678040370488403413528838166,5318297466570498306976340138734485526,5982911464462956243464276863940132886,
  6647525462355414179952213589145780246,7312139460247872116440150314351427606,7976753458140330052928087039557074966,8641367456032787989416023764762722326,9305981453925245925903960489968369686,9970595451817703862391897215174017046,10635209449710161798879833940379664406,11299823447602619735367770665585311766,
  664701664641290678513365294101102610,1994091919703035764780572729558499346,2658787047233908307914176447287197714,3323482174764780851047780165015896082,3988177302295653394181383882744594450,4652872429826525937314987600473292818,5317567557357398480448591318201991186,664701664641290678513365289269264398,
  1329396792172163221646969006997962766,1994091919703035764780572724726661134,2658787047233908307914176442455359502,3323482174764780851047780160184057870,3988177302295653394181383877912756238,4652872429826525937314987595641454606,5317567557357398480448591313370152974,5982262684888271023582195031098851342,
  664701664641290701409777945006931990,1329315662533748637897714670212579350,1993929660426206574385651395418226710,2658543658318664510873588120623874070,3323157656211122447361524845829521430,3987771654103580383849461571035168790,4652385651996038320337398296240816150,5316999649888496256825335021446463510,
  664782794279705308127502531567910934,1329396792172163244615439256773558294,1994010790064621181103375981979205654,2658624787957079117591312707184853014,3323238785849537054079249432390500374,3987852783741994990567186157596147734,4652466781634452927055122882801795094,5317080779526910863543059608007442454,
  664863923918119914845227118128889878,1329477921810577851333163843334537238,1994091919703035787821100568540184598,2658705917595493724309037293745831958,3323319915487951660796974018951479318,3987933913380409597284910744157126678,4652547911272867533772847469362774038,5317161909165325470260784194568421398,
  664945053556534521562951704689868822,1329559051448992458050888429895516182,1994173049341450394538825155101163542,2658787047233908331026761880306810902,3323401045126366267514698605512458262,3988015043018824204002635330718105622,4652629040911282140490572055923752982,5317243038803740076978508781129400342,
  665026183194949128280676291250847766,1329640181087407064768613016456495126,1994254178979865001256549741662142486,2658868176872322937744486466867789846,3323482174764780874232423192073437206,3988096172657238810720359917279084566,4652710170549696747208296642484731926,5317324168442154683696233367690379286,
  665107312833363734998400877811826710,1329721310725821671486337603017474070,1994335308618279607974274328223121430,2658949306510737544462211053428768790,3323563304403195480950147778634416150,3988177302295653417438084503840063510,4652791300188111353926021229045710870,5317405298080569290413957954251358230,
  665188442471778341716125464372805654,1329802440364236278204062189578453014,1994416438256694214691998914784100374,2659030436149152151179935639989747734,3323644434041610087667872365195395094,3988258431934068024155809090401042454,4652872429826525960643745815606689814,5317486427718983897131682540812337174,
  665269572110192948433850050933784598,1329883570002650884921786776139431958,1994497567895108821409723501345079318,2659111565787566757897660226550726678,3323725563680024694385596951756374038,3988339561572482630873533676962021398,4652953559464940567361470402167668758,5317567557357398503849407127373316118,
  665350701748607555151574637494763542,1329964699641065491639511362700410902,1994578697533523428127448087906058262,2659192695425981364615384813111705622,3323806693318439301103321538317352982,3988420691210897237591258263523000342,4653034689103355174079194988728647702,5317648686995813110567131713934295062,
  664701783504086188843434736038772754,1329396911034958731977038453767471122,1994092038565831275110642171496169490,2658787166096703818244245889224867858,664701783504086188843434733891289102,1329396911034958731977038451619987470,1994092038565831275110642169348685838,2658787166096703818244245887077384206,
  664701783504086212676534539470864406,1329315781396544149164471264676511766,1993929779289002085652407989882159126,2658543777181460022140344715087806486,664782913142500819394259126031843350,1329396911034958755882195851237490710,1994010908927416692370132576443138070,2658624906819874628858069301648785430]
private def E125 : List Nat := [
  664864042780915426111983712592822294,1329478040673373362599920437798469654,1994092038565831299087857163004117014,2658706036458289235575793888209764374,664945172419330032829708299153801238,1329559170311787969317645024359448598,1994173168204245905805581749565095958,2658787166096703842293518474770743318,
  664701842934879481098657744373743634,1329396970465752024232261462102442002,664701842934879481098657743300001806,1329396970465752024232261461028700174,664701842934879505364076724828078102,1329315840827337441852013450033725462,664782972573294112081801311389057046,1329396970465752048569738036594704406,
  664696137812046107787965313063125010,664696137812046107787965312526254094,664696137812046132266999612121907222,664696118002587627582642859160961042,664696118002587627582642858624090126,664696118002587651989619564181815318,664701882553796441509267467805982738,1329397010084668984642871185534681106,
  664701882553796441509267466732240910,1329397010084668984642871184460939278,664701882553796465630606444556550166,1329315880446254402118543169762197526,664783012192211072348331031117529110,1329397010084669008836267756323176470,664696098193129147377355589630885906,664696098193129147377355589094014990,
  664696098193129172000469892393435158,664696078383670667172033135728721938,664696078383670667172033135191851022,664696078383670691723089844453343254,664701951883274344768946615823171602,1329397079414146887902550333551869970,1994092206945019431036154051280568338,2658787334475891974169757769009266706,
  664701951883274344768946613138817038,1329397079414146887902550330867515406,1994092206945019431036154048596213774,2658787334475891974169757766324912142,3323482462006764517303361484053610510,664701951883274368277901594757005334,1329315949775732304765838319962652694,1993929947668190241253775045168300054,
  2658543945560648177741711770373947414,664783081521688974995626181317984278,1329397079414146911483562906523631638,1994011077306604847971499631729278998,2658625075199062784459436356934926358,664864211160103581713350767878963222,1329478209052561518201287493084610582,1994092206945019454689224218290257942,
  2658706204837477391177160943495905302,664945340798518188431075354439942166,1329559338690976124919012079645589526,1994173336583434061406948804851236886,2658787334475891997894885530056884246,665026470436932795148799941000921110,1329640468329390731636736666206568470,1994254466221848668124673391412215830,
  2658868464114306604612610116617863190,664702011315276562843898602542137362,1329397138846149105977502320270835730,664702011315276562843898601468395534,1329397138846149105977502319197093902,664702011315276587721807132318859286,1329316009207734524209743857524506646,664783140953691194439531718879838230,
  1329397138846149130927468444085485590,664696058574212186966785448617246738,664696058574212186966785448080375822,664696058574212212058199345835638806,664696038764753706761462994715082770,664696038764753706761462994178211854,664696038764753731780819297895546902,664702060837713837537546127657730066,
  1329397188368586380671149845386428434,664702060837713837537546126047117326,1329397188368586380671149843775815694,1994092315899458923804753561504514062,664702060837713862235354652267872278,1329316058730171798723291377473519638,664783190476128468953079238828851222,1329397188368586405441015964034498582,
  664864320114543075670803825389830166,1329478318007001012158740550595477526,664696018955295226556180123231518738,664696018955295226556180122694647822,664696018955295251827698423126130710,664695999889326125413850213727141906,664695999889326125413850543097446414,1329391127420198668547454260826144782,
  664695999889326150577286850518548502,664777129527740757295011437079527446,664695989241107506248218432610828306,664695989241107506248218432073957390,664695989241107531591772336310812694,664702189591940403954102459252670482,1329397317122812947087706176981368850,1994092444653685490221309894710067218,
  5317568082308048205889328483353559058,664702189591940403954102454420832270,1329397317122812947087706172149530638,1994092444653685490221309889878229006,2658787572184558033354913607606927374,3323482699715430576488517325335625742,3988177827246303119622121043064324110,4652872954777175662755724760793022478,
  5317568082308048205889328478521720846,5982263209838920749022932196250419214,664702189591940426238333424091889686,1993930185376856299214206874503184406,2658544183269314235702143599708831766,3323158181161772172190080324914479126,3987772179054230108678017050120126486,4652386176946688045165953775325773846,
  664783319230355032956058010652868630,1329397317122812969443994735858515990,1994011315015270905931931461064163350,2658625312907728842419868186269810710,3323239310800186778907804911475458070,3987853308692644715395741636681105430,4652467306585102651883678361886752790,5317081304477560588371615087092400150]
private def E126 : List Nat := [
  664864448868769639673782597213847574,1329478446761227576161719322419494934,1994092444653685512649656047625142294,2658706442546143449137592772830789654,3323320440438601385625529498036437014,3987934438331059322113466223242084374,4652548436223517258601402948447731734,5317162434115975195089339673653379094,
  664945578507184246391507183774826518,1329559576399642182879443908980473878,1994173574292100119367380634186121238,2658787572184558055855317359391768598,3323401570077015992343254084597415958,3988015567969473928831190809803063318,4652629565861931865319127535008710678,5317243563754389801807064260214358038,
  665026708145598853109231770335805462,1329640706038056789597168495541452822,1994254703930514726085105220747100182,2658868701822972662573041945952747542,3323482699715430599060978671158394902,3988096697607888535548915396364042262,4652710695500346472036852121569689622,5317324693392804408524788846775336982,
  665107837784013459826956356896784406,1329721835676471396314893082102431766,1994335833568929332802829807308079126,2658949831461387269290766532513726486,3323563829353845205778703257719373846,3988177827246303142266639982925021206,4652791825138761078754576708130668566,5317405823031219015242513433336315926,
  665188967422428066544680943457763350,1329802965314886003032617668663410710,1994416963207343939520554393869058070,2659030961099801876008491119074705430,3323644958992259812496427844280352790,3988258956884717748984364569486000150,4652872954777175685472301294691647510,5317486952669633621960238019897294870,
  665270097060842673262405530018742294,1329884094953300609750342255224389654,1994498092845758546238278980430037014,2659112090738216482726215705635684374,3323726088630674419214152430841331734,3988340086523132355702089156046979094,4652954084415590292190025881252626454,5317568082308048228677962606458273814,
  665351226699257279980130116579721238,1329965224591715216468066841785368598,1994579222484173152956003566991015958,2659193220376631089443940292196663318,3323807218269089025931877017402310678,3988421216161546962419813742607958038,4653035214054004898907750467813605398,5317649211946462835395687193019252758,
  664702308454735914284479764446117906,1329397435985608457418083482174816274,1994092563516481000551687199903514642,2658787691047353543685290917632213010,664702308454735914284479762298634254,1329397435985608457418083480027332622,1994092563516481000551687197756030990,2658787691047353543685290915484729358,
  664702308454735940027105809883299862,1329316306347193876515042535088947222,1993930304239651813002979260294594582,2658544302132109749490915985500241942,664783438093150546744830396444278806,1329397435985608483232767121649926166,1994011433878066419720703846855573526,2658625431770524356208640572061220886,
  664864567731565153462554983005257750,1329478565624023089950491708210905110,1994092563516481026438428433416552470,2658706561408938962926365158622199830,664945697369979760180279569566236694,1329559695262437696668216294771884054,1994173693154895633156153019977531414,2658787691047353569644089745183178774,
  664702367885529206539702772781088786,1329397495416401749673306490509787154,664702367885529206539702771707346958,1329397495416401749673306489436045326,664702367885529232714647995240513558,1329316365777987169202584720446160918,664783497523943839432372581801492502,1329397495416401775920309307007139862,
  664695969431649026043032318150508562,664695969431649026043032317613637646,664695969431649052431284995958603798,664695949622190545837709864248344594,664695949622190545837709863711473678,664695949622190572153904948018511894,664702407504446166950312496213327890,1329397535035318710083916213942026258,
  664702407504446166950312495139586062,1329397535035318710083916212868284430,664702407504446192981177714968985622,1329316405396904129469114440174632982,664783537142860799698902301529964566,1329397535035318736186839026735611926,664695929812732065632422594718269458,664695929812732065632422594181398542,
  664695929812732092164755276230131734,664695910003273585427100140816105490,664695910003273585427100140279234574,664695910003273611887375228290039830,664702476833924070209991644230516754,1329397604364796613343595361959215122,1994092731895669156477199079687913490,2658787859426541699610802797416611858,
  664702476833924070209991641546162190,1329397604364796613343595359274860558,1994092731895669156477199077003558926,2658787859426541699610802794732257294,3323482986957414242744406512460955662,664702476833924095628472865169440790,1329316474726382032116409590375088150,1993930472618839968604346315580735510,
  2658544470511297905092283040786382870,664783606472338702346197451730419734,1329397604364796638834134176936067094,1994011602257254575322070902141714454,2658625600149712511810007627347361814,664864736110753309063922038291398678,1329478734003211245551858763497046038,1994092731895669182039795488702693398]
private def E127 : List Nat := [
  2658706729788127118527732213908340758,664945865749167915781646624852377622,1329559863641625852269583350058024982,1994173861534083788757520075263672342,2658787859426541725245456800469319702,665026995387582522499371211413356566,1329640993280040458987307936619003926,1994254991172498395475244661824651286,
  2658868989064956331963181387030298646,664702536265926288284943630949482514,1329397663796798831418547348678180882,664702536265926288284943629875740686,1329397663796798831418547347604439054,664702536265926315072378402731294742,1329316534158384251560315127936942102,664783665904340921790102989292273686,
  1329397663796798858278039714497921046,664695890193815105221852453704630290,664695890193815105221852453167759374,664695890193815132222484729672335382,664695870384356625016529999802466322,664695870384356625016529999265595406,664695870384356651945104681732243478,664702585788363562978591156065075218,
  1329397713319236106112194873793773586,664702585788363562978591154454462478,1329397713319236106112194872183160846,1994092840850108649245798589911859214,664702585788363589585925922680307734,1329316583680821526073862647885955094,664783715426778196303650509241286678,1329397713319236132791587234446934038,
  664864845065192803021375095802265622,1329478842957650739509311821007912982,664695850574898144811247128318902290,664695850574898144811247127782031374,664695850574898171991983806962827286,664695831593553851041941261043957778,664695831593553851041941627995226126,1329390959124426394175545345723924494,
  664695831593553878114596314165641238,664776961231968484832320900726620182,664695820860710424503285437698211858,664695820860710424503285437161340942,664695820860710451756057720147509270,15951636210041276602761427754302930966,22597776188965855967640795006359404566,18610173331249522955430899241686499350,
  19939401327034438828406772692097794070,17945640462995479625660687103041830934,18610254460887937562148623828247478294,19274868458780395498636560553453125654,19939482456672853435124497278658773014,20604096454565311371612434003864420374,21268710452457769308100370729070067734,21933324450350227244588307454275715094,
  22597938448242685181076244179481362454,15287265601064062486426664788780220438,16616493596848978359402538239191515158,17281107594741436295890474964397162518,17945721592633894232378411689602809878,18610335590526352168866348414808457238,19274949588418810105354285140014104598,19939563586311268041842221865219751958,
  20604177584203725978330158590425399318,21268791582096183914818095315631046678,21933405579988641851306032040836694038,22598019577881099787793968766042341398,13958118734917561220168515924929904662,15287346730702477093144389375341199382,16616574726487392966120262825752494102,17281188724379850902608199550958141462,
  17945802722272308839096136276163788822,18610416720164766775584073001369436182,19275030718057224712072009726575083542,19939644715949682648559946451780730902,20604258713842140585047883176986378262,21268872711734598521535819902192025622,21933486709627056458023756627397672982,22598100707519514394511693352603320342,
  15287427860340891699862113961902178326,15952041858233349636350050687107825686,16616655856125807572837987412313473046,17281269854018265509325924137519120406,17945883851910723445813860862724767766,18610497849803181382301797587930415126,19275111847695639318789734313136062486,19939725845588097255277671038341709846,
  20604339843480555191765607763547357206,21268953841373013128253544488753004566,21933567839265471064741481213958651926,22598181837157929001229417939164299286,13293666996301932497116028372846215190,13958280994194390433603965098051862550,14622894992086848370091901823257509910,15287508989979306306579838548463157270,
  15952122987871764243067775273668804630,16616736985764222179555711998874451990,17281350983656680116043648724080099350,17945964981549138052531585449285746710,18610578979441595989019522174491394070,19275192977334053925507458899697041430,19939806975226511861995395624902688790,20604420973118969798483332350108336150,
  21269034971011427734971269075313983510,21933648968903885671459205800519630870,22598262966796343607947142525725278230,13293748125940347103833752959407194134,13958362123832805040321689684612841494,14622976121725262976809626409818488854,15287590119617720913297563135024136214,15952204117510178849785499860229783574,
  16616818115402636786273436585435430934,17281432113295094722761373310641078294,17946046111187552659249310035846725654,18610660109080010595737246761052373014,19275274106972468532225183486258020374,19939888104864926468713120211463667734,20604502102757384405201056936669315094,21269116100649842341688993661874962454,
  21933730098542300278176930387080609814,22598344096434758214664867112286257174,13958443253471219647039414271173820438,14623057251363677583527350996379467798,15287671249256135520015287721585115158,15952285247148593456503224446790762518,16616899245041051392991161171996409878,17281513242933509329479097897202057238]
private def E128 : List Nat := [
  17946127240825967265967034622407704598,18610741238718425202454971347613351958,19275355236610883138942908072818999318,19939969234503341075430844798024646678,20604583232395799011918781523230294038,21269197230288256948406718248435941398,21933811228180714884894654973641588758,22598425226073172821382591698847236118,
  11964682389432260444293328682117857302,12629296387324718380781265407323504662,13293910385217176317269202132529152022,13958524383109634253757138857734799382,14623138381002092190245075582940446742,15287752378894550126733012308146094102,15952366376787008063220949033351741462,16616980374679465999708885758557388822,
  17281594372571923936196822483763036182,17946208370464381872684759208968683542,18610822368356839809172695934174330902,19275436366249297745660632659379978262,19940050364141755682148569384585625622,20604664362034213618636506109791272982,21269278359926671555124442834996920342,21933892357819129491612379560202567702,
  22598506355711587428100316285408215062,12629377516963132987498989993884483606,13293991514855590923986926719090130966,13958605512748048860474863444295778326,14623219510640506796962800169501425686,15287833508532964733450736894707073046,15952447506425422669938673619912720406,16617061504317880606426610345118367766,
  17281675502210338542914547070324015126,17946289500102796479402483795529662486,18610903497995254415890420520735309846,19275517495887712352378357245940957206,19940131493780170288866293971146604566,20604745491672628225354230696352251926,21269359489565086161842167421557899286,21933973487457544098330104146763546646,
  22598587485350002034818040871969194006,11300230650816631721240841130034167830,11964844648709089657728777855239815190,12629458646601547594216714580445462550,13294072644494005530704651305651109910,13958686642386463467192588030856757270,14623300640278921403680524756062404630,15287914638171379340168461481268051990,
  15952528636063837276656398206473699350,16617142633956295213144334931679346710,17281756631848753149632271656884994070,17946370629741211086120208382090641430,18610984627633669022608145107296288790,19275598625526126959096081832501936150,19940212623418584895584018557707583510,20604826621311042832071955282913230870,
  21269440619203500768559892008118878230,21934054617095958705047828733324525590,22598668614988416641535765458530172950,11300311780455046327958565716595146774,11964925778347504264446502441800794134,12629539776239962200934439167006441494,13294153774132420137422375892212088854,13958767772024878073910312617417736214,
  14623381769917336010398249342623383574,15287995767809793946886186067829030934,15952609765702251883374122793034678294,16617223763594709819862059518240325654,17281837761487167756349996243445973014,17946451759379625692837932968651620374,18611065757272083629325869693857267734,19275679755164541565813806419062915094,
  19940293753056999502301743144268562454,20604907750949457438789679869474209814,21269521748841915375277616594679857174,21934135746734373311765553319885504534,22598749744626831248253490045091151894,10635778912201002998188353577950478358,11300392910093460934676290303156125718,11965006907985918871164227028361773078,
  12629620905878376807652163753567420438,13294234903770834744140100478773067798,13958848901663292680628037203978715158,14623462899555750617115973929184362518,15288076897448208553603910654390009878,15952690895340666490091847379595657238,16617304893233124426579784104801304598,17281918891125582363067720830006951958,
  17946532889018040299555657555212599318,18611146886910498236043594280418246678,19275760884802956172531531005623894038,19940374882695414109019467730829541398,20604988880587872045507404456035188758,21269602878480329981995341181240836118,21934216876372787918483277906446483478,22598830874265245854971214631652130838,
  10635860041839417604906078164511457302,11300474039731875541394014889717104662,11965088037624333477881951614922752022,12629702035516791414369888340128399382,13294316033409249350857825065334046742,13958930031301707287345761790539694102,14623544029194165223833698515745341462,15288158027086623160321635240950988822,
  15952772024979081096809571966156636182,16617386022871539033297508691362283542,17282000020763996969785445416567930902,17946614018656454906273382141773578262,18611228016548912842761318866979225622,19275842014441370779249255592184872982,19940456012333828715737192317390520342,20605070010226286652225129042596167702,
  21269684008118744588713065767801815062,21934298006011202525201002493007462422,22598912003903660461688939218213109782,10635941171477832211623802751072436246,11300555169370290148111739476278083606,11965169167262748084599676201483730966,12629783165155206021087612926689378326,13294397163047663957575549651895025686,
  13959011160940121894063486377100673046,14623625158832579830551423102306320406,15288239156725037767039359827511967766,15952853154617495703527296552717615126,16617467152509953640015233277923262486,17282081150402411576503170003128909846,17946695148294869512991106728334557206,18611309146187327449479043453540204566]
private def E129 : List Nat := [
  19275923144079785385966980178745851926,19940537141972243322454916903951499286,20605151139864701258942853629157146646,21269765137757159195430790354362794006,21934379135649617131918727079568441366,11300636299008704754829464062839062550,11965250296901162691317400788044709910,12629864294793620627805337513250357270,
  13294478292686078564293274238456004630,13959092290578536500781210963661651990,14623706288470994437269147688867299350,15288320286363452373757084414072946710,15952934284255910310245021139278594070,16617548282148368246732957864484241430,17282162280040826183220894589689888790,17946776277933284119708831314895536150,
  18611390275825742056196768040101183510,19276004273718199992684704765306830870,19940618271610657929172641490512478230,20605232269503115865660578215718125590,21269846267395573802148514940923772950,21934460265288031738636451666129420310,9969461697063581323460288670389600278,9304928828809537993690076531744931862,
  9969542826701995930178013256950579222,10634156824594453866665949982156226582,11298770822486911803153886707361873942,8640395960555494663919864393100263446,9305009958447952600407801118305910806,9969623956340410536895737843511558166,10634237954232868473383674568717205526,11298851952125326409871611293922852886,
  7311249094408993397661715529249947670,7975863092301451334149652254455595030,9305091088086367207125525704866889750,9969705085978825143613462430072537110,10634319083871283080101399155278184470,11298933081763741016589335880483831830,5982102228262492131403566665399631894,6646716226154950067891503390605279254,
  7311330224047408004379440115810926614,7975944221939865940867376841016573974,8640558219832323877355313566222221334,9305172217724781813843250291427868694,9969786215617239750331187016633516054,10634400213509697686819123741839163414,11299014211402155623307060467044810774,5317569360008448801633354526754963478,
  5982183357900906738121291251960610838,6646797355793364674609227977166258198,7311411353685822611097164702371905558,7976025351578280547585101427577552918,8640639349470738484073038152783200278,9305253347363196420560974877988847638,9969867345255654357048911603194494998,10634481343148112293536848328400142358,
  11299095341040570230024785053605789718,4653036491754405471863142388110295062,5317650489646863408351079113315942422,5982264487539321344839015838521589782,6646878485431779281326952563727237142,7311492483324237217814889288932884502,7976106481216695154302826014138531862,8640720479109153090790762739344179222,
  9305334477001611027278699464549826582,9969948474894068963766636189755473942,10634562472786526900254572914961121302,11299176470678984836742509640166768662,3988503623500362142092930249465626646,4653117621392820078580866974671274006,5317731619285278015068803699876921366,5982345617177735951556740425082568726,
  6646959615070193888044677150288216086,7311573612962651824532613875493863446,7976187610855109761020550600699510806,8640801608747567697508487325905158166,9305415606640025633996424051110805526,9970029604532483570484360776316452886,10634643602424941506972297501522100246,11299257600317399443460234226727747606,
  3988584753138776748810654836026605590,4653198751031234685298591561232252950,5317812748923692621786528286437900310,5982426746816150558274465011643547670,6647040744708608494762401736849195030,7311654742601066431250338462054842390,7976268740493524367738275187260489750,8640882738385982304226211912466137110,
  9305496736278440240714148637671784470,9970110734170898177202085362877431830,10634724732063356113690022088083079190,11299338729955814050177958813288726550,3988665882777191355528379422587584534,4653279880669649292016316147793231894,5317893878562107228504252872998879254,5982507876454565164992189598204526614,
  6647121874347023101480126323410173974,7311735872239481037968063048615821334,7976349870131938974455999773821468694,8640963868024396910943936499027116054,9305577865916854847431873224232763414,9970191863809312783919809949438410774,10634805861701770720407746674644058134,11299419859594228656895683399849705494,
  3324133014523148025758167283942916118,3988747012415605962246104009148563478,4653361010308063898734040734354210838,5317975008200521835221977459559858198,5982589006092979771709914184765505558,6647203003985437708197850909971152918,7311817001877895644685787635176800278,7976430999770353581173724360382447638,
  8641044997662811517661661085588094998,9305658995555269454149597810793742358,9970272993447727390637534535999389718,10634886991340185327125471261205037078,11299500989232643263613407986410684438,3324214144161562632475891870503895062,3988828142054020568963828595709542422,4653442139946478505451765320915189782,
  5318056137838936441939702046120837142,5982670135731394378427638771326484502,6647284133623852314915575496532131862,7311898131516310251403512221737779222,7976512129408768187891448946943426582,8641126127301226124379385672149073942,9305740125193684060867322397354721302,9970354123086141997355259122560368662]
private def E130 : List Nat := [
  10634968120978599933843195847766016022,11299582118871057870331132572971663382,3324295273799977239193616457064874006,3988909271692435175681553182270521366,4653523269584893112169489907476168726,5318137267477351048657426632681816086,5982751265369808985145363357887463446,6647365263262266921633300083093110806,
  7311979261154724858121236808298758166,7976593259047182794609173533504405526,8641207256939640731097110258710052886,9305821254832098667585046983915700246,9970435252724556604072983709121347606,10635049250617014540560920434326994966,11299663248509472477048857159532642326,3324376403438391845911341043625852950,
  3988990401330849782399277768831500310,4653604399223307718887214494037147670,5318218397115765655375151219242795030,5982832395008223591863087944448442390,6647446392900681528351024669654089750,7312060390793139464838961394859737110,7976674388685597401326898120065384470,8641288386578055337814834845271031830,
  9305902384470513274302771570476679190,9970516382362971210790708295682326550,10635130380255429147278645020887973910,11299744378147887083766581746093621270,3324457533076806452629065630186831894,3989071530969264389117002355392479254,4653685528861722325604939080598126614,5318299526754180262092875805803773974,
  5982913524646638198580812531009421334,6647527522539096135068749256215068694,7312141520431554071556685981420716054,7976755518324012008044622706626363414,8641369516216469944532559431832010774,9305983514108927881020496157037658134,9970597512001385817508432882243305494,10635211509893843753996369607448952854,
  11299825507786301690484306332654600214,3988179362479335335534919088569647122,4652874490010207878668522806298345490,5317569617541080421802126524027043858,3323484234948462792401315366009110542,3988179362479335335534919083737808910,4652874490010207878668522801466507278,5317569617541080421802126519195205646,
  5982264745071952964935730236923904014,2658545718502346459721113106393432086,3323159716394804396209049831599079446,3987773714287262332696986556804726806,4652387712179720269184923282010374166,5317001710072178205672860007216021526,1994012850248303129950900967748763670,2658626848140761066438837692954411030,
  3323240846033219002926774418160058390,3987854843925676939414711143365705750,4652468841818134875902647868571353110,5317082839710592812390584593777000470,1994093979886717736668625554309742614,2658707977779175673156562279515389974,3323321975671633609644499004721037334,3987935973564091546132435729926684694,
  4652549971456549482620372455132332054,5317163969349007419108309180337979414,1329561111632674406898413415665074198,1994175109525132343386350140870721558,2658789107417590279874286866076368918,3323403105310048216362223591282016278,3988017103202506152850160316487663638,4652631101094964089338097041693310998,
  5317245098987422025826033766898958358,665028243378631077128201277020405782,1329642241271089013616138002226053142,1994256239163546950104074727431700502,2658870237056004886592011452637347862,3323484234948462823079948177842995222,3988098232840920759567884903048642582,4652712230733378696055821628254289942,
  5317326228625836632543758353459937302,665109373017045683845925863581384726,1329723370909503620333862588787032086,1994337368801961556821799313992679446,2658951366694419493309736039198326806,3323565364586877429797672764403974166,3988179362479335366285609489609621526,4652793360371793302773546214815268886,
  5317407358264251239261482940020916246,665190502655460290563650450142363670,1329804500547918227051587175348011030,1994418498440376163539523900553658390,2659032496332834100027460625759305750,3323646494225292036515397350964953110,3988260492117749973003334076170600470,4652874490010207909491270801376247830,
  5317488487902665845979207526581895190,665271632293874897281375036703342614,1329885630186332833769311761908989974,1994499628078790770257248487114637334,2659113625971248706745185212320284694,3323727623863706643233121937525932054,3988341621756164579721058662731579414,4652955619648622516208995387937226774,
  5317569617541080452696932113142874134,665352761932289503999099623264321558,1329966759824747440487036348469968918,1994580757717205376974973073675616278,2659194755609663313462909798881263638,3323808753502121249950846524086910998,3988422751394579186438783249292558358,4653036749287037122926719974498205718,
  5317650747179495059414656699703853078,664703843687768130196969941863825426,1329398971218640673330573659592523794,1994094098749513216464177377321222162,2658789226280385759597781095049920530,664703843687768130196969939716341774,1329398971218640673330573657445040142,1994094098749513216464177375173738510,
  2658789226280385759597781092902436878,664703843687768161524059525240422422,1329317841580226098011996250446069782,1993931839472684034499932975651717142,2658545837365141970987869700857364502,664784973326182768241784111801401366,1329398971218640704729720837007048726,1994012969111098641217657562212696086]
private def E131 : List Nat := [
  2658626967003556577705594287418343446,664866102964597374959508698362380310,1329480100857055311447445423568027670,1994094098749513247935382148773675030,2658708096641971184423318873979322390,664947232603011981677233284923359254,1329561230495469918165170010129006614,1994175228387927854653106735334653974,
  2658789226280385791141043460540301334,664703903118561422452192950198796306,1329399030649433965585796667927494674,664703903118561422452192949125054478,1329399030649433965585796666853752846,664703903118561454211601710597636118,1329317901011019390699538435803283478,664785032756976060929326297158615062,
  1329399030649433997417263022364262422,664695801051251944298547923982024722,664695801051251944298547923445153806,664695801051251976270507675729625110,664695781241793464093225470079860754,664695781241793464093225469542989838,664695781241793495993127627789533206,664703942737478382862802673631035410,
  1329399070268350925996406391359733778,664703942737478382862802672557293582,1329399070268350925996406390285991950,664703942737478414478131430326108182,1329317940629936350966068155531755542,664785072375893021195856016887087126,1329399070268350957683792742092734486,664695761432334983887938200549785618,
  664695761432334983887938200012914702,664695761432335016003977956001153046,664695741622876503682615746647621650,664695741622876503682615746110750734,664695741622876535726597908061061142,664704012066956286122481821648224274,1329399139597828829256085539376922642,1994094267128701372389689257105621010,
  2658789394659573915523292974834319378,664704012066956286122481818963869710,1329399139597828829256085536692568078,1994094267128701372389689254421266446,2658789394659573915523292972149964814,3323484522190446458656896689878663182,664704012066956317125426580526563350,1329318009959414253613363305732210710,
  1993932007851872190101300030937858070,2658546005744330126589236756143505430,664785141705370923843151167087542294,1329399139597828860331087892293189654,1994013137490286796819024617498837014,2658627135382744733306961342704484374,664866271343785530560875753648521238,1329480269236243467048812478854168598,
  1994094267128701403536749204059815958,2658708265021159340024685929265463318,664947400982200137278600340209500182,1329561398874658073766537065415147542,1994175396767116010254473790620794902,2658789394659573946742410515826442262,665028530620614743996324926770479126,1329642528513072680484261651976126486,
  1994256526405530616972198377181773846,2658870524297988553460135102387421206,664704071498958504197433808367190034,1329399199029831047331037526095888402,664704071498958504197433807293448206,1329399199029831047331037525022146574,664704071498958536569332118088417302,1329318069391416473057268843294064662,
  664785201137373143287056704649396246,1329399199029831079774993429855043606,664695721813418023477368059536146450,664695721813418023477368058999275534,664695721813418056061707409443356694,664695702003959543272045605633982482,664695702003959543272045605097111566,664695702003959575784327361503264790,
  664704121021395778891081333482782738,1329399248552268322024685051211481106,664704121021395778891081331872169998,1329399248552268322024685049600868366,1994094376083140865158288767329566734,664704121021395811082879638037430294,1329318118913853747570816363243077654,664785250659810417800604224598409238,
  1329399248552268354288540949804056598,664866380298225024518328811159388182,1329480378190682961006265536365035542,664695682194501063066762734150418450,664695682194501063066762733613547534,664695682194501095831206486733848598,664695663421092010271173084924936210,664695663421092010271173544218001422,
  1329390790951964553404777261946699790,664695663421092042927535304327921686,664776793059506649645259890888900630,664695652480313342758801043529728018,664695652480313342758801042992857102,664695652480313375595280399918530582,4652875014960857604109259971449913362,5317570142491730147242863689178611730,
  1994094504837367431574845095703281678,2658789632368239974708448813431980046,4652875014960857604109259966618075150,5317570142491730147242863684346773518,5982265270022602690376467402075471886,1329318247668080311573795135067095062,3987774239237912057525542035889684502,4652388237130369994013478761095331862,
  5317002235022827930501415486300979222,664785379414036981803582996422426646,1329399377306494918291519721628074006,1994013375198952854779456446833721366,2658627373091410791267393172039368726,3323241370983868727755329897245016086,3987855368876326664243266622450663446,4652469366768784600731203347656310806,
  5317083364661242537219140072861958166,664866509052451588521307582983405590,1329480506944909525009244308189052950,1994094504837367461497181033394700310,2658708502729825397985117758600347670,3323322500622283334473054483805995030,3987936498514741270960991209011642390,4652550496407199207448927934217289750]
private def E132 : List Nat := [
  5317164494299657143936864659422937110,664947638690866195239032169544384534,1329561636583324131726968894750031894,1994175634475782068214905619955679254,2658789632368240004702842345161326614,3323403630260697941190779070366973974,3988017628153155877678715795572621334,4652631626045613814166652520778268694,
  5317245623938071750654589245983916054,665028768329280801956756756105363478,1329642766221738738444693481311010838,1994256764114196674932630206516658198,2658870762006654611420566931722305558,3323484759899112547908503656927952918,3988098757791570484396440382133600278,4652712755684028420884377107339247638,
  5317326753576486357372313832544894998,665109897967695408674481342666342422,1329723895860153345162418067871989782,1994337893752611281650354793077637142,2658951891645069218138291518283284502,3323565889537527154626228243488931862,3988179887429985091114164968694579222,4652793885322443027602101693900226582,
  5317407883214900964090038419105873942,665191027606110015392205929227321366,1329805025498567951880142654432968726,1994419023391025888368079379638616086,2659033021283483824856016104844263446,3323647019175941761343952830049910806,3988261017068399697831889555255558166,4652875014960857634319826280461205526,
  5317489012853315570807763005666852886,665272157244524622109930515788300310,1329886155136982558597867240993947670,1994500153029440495085803966199595030,2659114150921898431573740691405242390,3323728148814356368061677416610889750,3988342146706814304549614141816537110,4652956144599272241037550867022184470,
  5317570142491730177525487592227831830,665353286882939228827655102349279254,1329967284775397165315591827554926614,1994581282667855101803528552760573974,2659195280560313038291465277966221334,3323809278452770974779402003171868694,3988423276345228911267338728377516054,4653037274237686847755275453583163414,
  5317651272130144784243212178788810774,664704368638417855638014970271170578,1329399496169290398771618687999868946,1994094623700162941905222405728567314,2658789751231035485038826123457265682,664704368638417855638014968123686926,1329399496169290398771618685852385294,1994094623700162941905222403581083662,
  2658789751231035485038826121309782030,664704368638417888874630795652857878,1329318366530875825362567520858505238,1993932364423333761850504246064152598,2658546362315791698338440971269799958,664785498276832495592355382213836822,1329399496169290432080292107419484182,1994013494061748368568228832625131542,
  2658627491954206305056165557830778902,664866627915247102310079968774815766,1329480625807705038798016693980463126,1994094623700162975285953419186110486,2658708621592620911773890144391757846,664947757553661709027804555335794710,1329561755446119645515741280541442070,1994175753338577582003678005747089430,
  2658789751231035518491614730952736790,664704428069211147893237978606141458,1329399555600083691026841696334839826,664704428069211147893237977532399630,1329399555600083691026841695261097998,664704428069211181562172981010071574,1329318425961669118050109706215718934,664785557707625788279897567571050518,
  1329399555600083724767834292776697878,664695632670854862553614929069408274,664695632670854862553614928532537358,664695632670854896434793059566321686,664695612861396382348292475167244306,664695612861396382348292474630373390,664695612861396416157413011626229782,664704467688128108303847702038380562,
  1329399595219000651437451419767078930,664704467688128108303847700964638734,1329399595219000651437451418693337102,664704467688128141828702700738543638,1329318465580586078316639425944190998,664785597326542748546427287299522582,1329399595219000685034364012505169942,664695593051937902143005205637169170,
  664695593051937902143005205100298254,664695593051937936168263339837849622,664695573242479421937682751735005202,664695573242479421937682751198134286,664695573242479455890883291897757718,1994094792079351097830734285512966162,2658789919610223640964338003241664530,664704537017606011563526847371214862,
  1329399664548478554697130565099913230,1994094792079351097830734282828611598,2658789919610223640964338000557309966,3323485047141096184097941718286008334,664704537017606044475997850938998806,1329318534910063980963934576144646166,1993932532802521917451871301350293526,2658546530694979853939808026555940886,
  664785666656020651193722437499977750,1329399664548478587681659162705625110,1994013662440936524169595887911272470,2658627660333394460657532613116919830,664866796294435257911447024060956694,1329480794186893194399383749266604054,1994094792079351130887320474472251414,2658708789971809067375257199677898774,
  664947925932849864629171610621935638,1329561923825307801117108335827582998,1994175921717765737605045061033230358,2658789919610223674092981786238877718,665029055571264471346896197182914582,1329643053463722407834832922388561942,1994257051356180344322769647594209302,2658871049248638280810706372799856662]
private def E133 : List Nat := [
  664704596449608229638478836774535186,1329399723980480772772082554503233554,664704596449608229638478835700793358,1329399723980480772772082553429491726,664704596449608263919903388500852758,1329318594342066200407840113706500118,664785726088022870637627975061831702,1329399723980480807125564700267479062,
  664695553433020941732435064623530002,664695553433020941732435064086659086,664695553433020976225992793280053270,664695533623562461527112610721366034,664695533623562461527112610184495118,664695533623562495948612745339961366,1329399773502918047465730079618826258,664704645972045504332126360279515150,
  1329399773502918047465730078008213518,1994094901033790590599333795736911886,664704645972045538433450908449865750,1329318643864503474921387633655513110,664785775610460145151175495010844694,1329399773502918081639112220216492054,664866905248874751868900081571823638,1329480903141332688356836806777470998,
  664695513814103981321829739237802002,664695513814103981321829738700931086,664695513814104015995491870570545174,664695495125319735899264629115781134,1329390622656192279032868346844479502,664695495125319770464844767975014422,664776624763734377182569354535993366,664695484099916261013868048080240654,
  664695484099916295759565783755227158,7311656129263160016348525304983126034,7976351256794032559482129022711824402,8641046384324905102615732740440522770,9305741511855777645749336458169221138,9970436639386650188882940175897919506,10635131766917522732016543893626617874,6646230834986556040732748545746108438,
  7975458830771471913708621996157403158,8640072828663929850196558721363050518,9304686826556387786684495446568697878,9969300824448845723172432171774345238,10633914822341303659660368896979992598,11298528820233761596148305622185639958,5981697966732512710962536407101440022,7310925962517428583938409857512734742,
  7975539960409886520426346582718382102,8640153958302344456914283307924029462,9304767956194802393402220033129676822,9969381954087260329890156758335324182,10633995951979718266378093483540971542,11298609949872176202866030208746618902,5317165098478469381192324268456771606,6646393094263385254168197718868066326,
  7311007092155843190656134444073713686,7975621090048301127144071169279361046,8640235087940759063632007894485008406,9304849085833217000119944619690655766,9969463083725674936607881344896303126,10634077081618132873095818070101950486,11298691079510590809583754795307597846,4652632230224426051422112129812103190,
  7311088221794257797373859030634692630,7975702219686715733861795755840339990,8640316217579173670349732481045987350,9304930215471631606837669206251634710,9969544213364089543325605931457282070,10634158211256547479813542656662929430,11298772209149005416301479381868576790,3988099361970382721651899991167434774,
  5981941355647756531115710166784376854,6646555353540214467603646891990024214,7311169351432672404091583617195671574,7975783349325130340579520342401318934,8640397347217588277067457067606966294,9305011345110046213555393792812613654,9969625343002504150043330518018261014,10634239340894962086531267243223908374,
  11298853338787420023019203968429555734,3323566493716339391881687852522766358,4652794489501255264857561302934061078,5982022485286171137833434753345355798,6646636483178629074321371478551003158,7311250481071087010809308203756650518,7975864478963544947297244928962297878,8640478476856002883785181654167945238,
  9305092474748460820273118379373592598,9969706472640918756761055104579239958,10634320470533376693248991829784887318,11298934468425834629736928554990534678,2659033625462296062111475713878097942,5317489617032127808063222614700687382,5982103614924585744551159339906334742,6646717612817043681039096065111982102,
  7311331610709501617527032790317629462,7975945608601959554014969515523276822,8640559606494417490502906240728924182,9305173604386875426990842965934571542,9969787602279333363478779691140218902,10634401600171791299966716416345866262,11299015598064249236454653141551513622,1994500757208252732341263575233429526,
  3988342750885626541805073750850371606,4652956748778084478293010476056018966,5317570746670542414780947201261666326,5982184744563000351268883926467313686,6646798742455458287756820651672961046,7311412740347916224244757376878608406,7976026738240374160732694102084255766,8640640736132832097220630827289903126,
  9305254734025290033708567552495550486,9969868731917747970196504277701197846,10634482729810205906684441002906845206,11299096727702663843172377728112492566,1329967888954209402571051436588761110,3323809882631583212034861612205703190,3988423880524041148522798337411350550,4653037878416499085010735062616997910,
  5317651876308957021498671787822645270,5982265874201414957986608513028292630,6646879872093872894474545238233939990,7311493869986330830962481963439587350,7976107867878788767450418688645234710,8640721865771246703938355413850882070,9305335863663704640426292139056529430,9969949861556162576914228864262176790]
private def E134 : List Nat := [
  10634563859448620513402165589467824150,11299177857341078449890102314673471510,3323891012269997818752586198766682134,3988505010162455755240522923972329494,4653119008054913691728459649177976854,5317733005947371628216396374383624214,5982347003839829564704333099589271574,6646961001732287501192269824794918934,
  7311574999624745437680206550000566294,7976188997517203374168143275206213654,8640802995409661310656080000411861014,9305416993302119247144016725617508374,9970030991194577183631953450823155734,10634644989087035120119890176028803094,11299258986979493056607826901234450454,4653200137693328298446184235738955798,
  5317814135585786234934120960944603158,5982428133478244171422057686150250518,6647042131370702107909994411355897878,7311656129263160044397931136561545238,7976270127155617980885867861767192598,8640884125048075917373804586972839958,9305498122940533853861741312178487318,9970112120832991790349678037384134678,
  10634726118725449726837614762589782038,1329400239017938777373075990806331410,1994095366548811320506679708535029778,3988180749141428949907490861721124882,4652875876672301493041094579449823250,5317571004203174036174698297178521618,1994095366548811320506679703703191566,1993933107271982142649779736994218006,
  2658547105164440079137716462199865366,3323161103056898015625653187405512726,3987775100949355952113589912611160086,4652389098841813888601526637816807446,5317003096734271825089463363022454806,664786241125480876391630873143902230,1994014236910396749367504323555196950,2658628234802854685855441048760844310,
  3323242232695312622343377773966491670,3987856230587770558831314499172139030,4652470228480228495319251224377786390,5317084226372686431807187949583433750,664867370763895483109355459704881174,1329481368656353419597292184910528534,1994095366548811356085228910116175894,2658709364441269292573165635321823254,
  3323323362333727229061102360527470614,3987937360226185165549039085733117974,4652551358118643102036975810938765334,5317165356011101038524912536144412694,664948500402310089827080046265860118,1329562498294768026315016771471507478,1994176496187225962802953496677154838,2658790494079683899290890221882802198,
  3323404491972141835778826947088449558,3988018489864599772266763672294096918,4652632487757057708754700397499744278,5317246485649515645242637122705391638,1329643627933182633032741358032486422,1994257625825640569520678083238133782,2658871623718098506008614808443781142,3323485621610556442496551533649428502,
  3988099619503014378984488258855075862,4652713617395472315472424984060723222,5317327615287930251960361709266370582,665110759679139303262529219387818006,1329724757571597239750465944593465366,1994338755464055176238402669799112726,2658952753356513112726339395004760086,3323566751248971049214276120210407446,
  3988180749141428985702212845416054806,4652794747033886922190149570621702166,5317408744926344858678086295827349526,1329805887210011846468190531154444310,1994419885102469782956127256360091670,2659033882994927719444063981565739030,3323647880887385655932000706771386390,3988261878779843592419937431977033750,
  4652875876672301528907874157182681110,5317489874564759465395810882388328470,1329887016848426453185915117715423254,1994501014740884389673851842921070614,2659115012633342326161788568126717974,3323729010525800262649725293332365334,3988343008418258199137662018538012694,4652957006310716135625598743743660054,
  5317571004203174072113535468949307414,1329968146486841059903639704276402198,1994582144379298996391576429482049558,2659196142271756932879513154687696918,3323810140164214869367449879893344278,3988424138056672805855386605098991638,4653038135949130742343323330304638998,5317652133841588678831260055510286358,
  664705230349861744569541715015303186,1329400357880734287703145432744001554,1994095485411606830836749150472699922,2658790612942479373970352868201398290,1994095485411606830836749148325216270,1329319228242319717428599606252503062,1993933226134777653916536331458150422,2658547224027235590404473056663797782,
  664786359988276387658387467607834646,1329400357880734324146324192813482006,1994014355773192260634260918019129366,2658628353665650197122197643224776726,1329481487519148930864048779374460950,1994095485411606867351985504580108310,2658709483304064803839922229785755670,664948619265105601093836640729792534,
  1329562617157563537581773365935439894,1994176615050021474069710091141087254,2658790612942479410557646816346734614,664705289780655036824764723350274066,1329400417311527579958368441078972434,664705289780655073628205066404069398,1329319287673113010116141791609716758,664786419419069680345929652965048342,
  1329400417311527616833866378170695702,664695464290457780808831467738169362,664695464290457817824057542047793174,664695444480999300603509013836005394,664695444480999300603509013299134478,664695444480999337546677494107701270,664705329399571997235374446782513170,1329400456930444540368978164511211538]
private def E135 : List Nat := [
  664705329399571997235374445708771342,1329400456930444540368978163437469710,664705329399572033894734786132541462,1329319327292029970382671511338188822,664786459037986640612459372693520406,1329400456930444577100396097899167766,664695424671540820398221744305930258,664695424671540820398221743769059342,
  664695424671540857557527822319321110,664695404862082340192899290403766290,664695404862082340192899289866895374,664695404862082377280147774379229206,664705398729049900495053594799702034,1329400526259922443628657312528400402,1994095653790794986762261030257098770,2658790781321667529895864747985797138,
  664705398729049900495053592115347470,1329400526259922443628657309844045838,1994095653790794986762261027572744206,2658790781321667529895864745301442574,3323485908852540073029468463030140942,664705398729049936542029936332996630,1329319396621507873029966661538643990,1993933394513965809517903386744291350,
  2658547392406423746005840111949938710,664786528367464543259754522893975574,1329400526259922479747691248099622934,1994014524152380416235627973305270294,2658628522044838352723564698510917654,664867658005879149977479109454954518,1329481655898337086465415834660601878,1994095653790795022953352559866249238,
  2658709651683252959441289285071896598,664948787644293756695203696015933462,1329562785536751693183140421221580822,1994176783429209629671077146427228182,2658790781321667566159013871632875542,665029917282708363412928282576912406,1329643915175166299900865007782559766,1994257913067624236388801732988207126,
  2658871910960082172876738458193854486,664705458161052118570005581518667794,1329400585691924661703609299247366162,664705458161052118570005580444925966,1329400585691924661703609298173624334,664705458161052155985935473894850582,1329319456053510092473872199100497942,664786587799466762703660060455829526,
  1329400585691924699191596785661476886,664695385052623859987651603292291090,664695385052623859987651602755420174,664695385052623897615257275761524758,664695365243165379782329149390127122,664695365243165379782329148853256206,664695365243165417337877227821432854,664705507683489393263653106634260498,
  1329400635214361936397256824362958866,664705507683489393263653105023647758,1329400635214361936397256822752346126,664705507683489430499482993843863574,1329319505575947366987419719049510934,664786637321904037217207580404842518,1329400635214361973705144305610489878,664867766960318643934932166965821462,
  1329481764852776580422868892171468822,664695345433706899577046277906563090,664695345433706899577046277369692174,664695345433706937384756353052016662,664695326870650939394402105079955474,664695326870650939394402657788559374,1329390454401523482528006375517257742,664695326870650977094030740460503062,
  664776456509065583811755327021482006,664695315719519179269084587285872658,664695315719519179269084586749001742,664695315719519217148830266236698646,664705636437715959680209438229200914,1329400763968588502813813155957899282,1994095891499461045947416873686597650,2658791019030333589081020591415296018,
  3323486146561206132214624309143994386,3988181274092078675348228026872692754,4652876401622951218481831744601391122,664705636437715959680209433397362702,1329400763968588502813813151126061070,3323161628007547740454208666490470422,3987775625900005676942145391696117782,4652389623792463613430082116901765142,
  5317003621684921549918018842107412502,3323242757645962347171933253051449366,3987856755538420283659869978257096726,4652470753430878220147806703462744086,5317084751323336156635743428668391446,3987937885176834890377594564818075670,4652551883069292826865531290023723030,5317165880961750763353468015229370390,
  664705755300511470010586743422648338,1329400882831384013144190461151346706,1994096010362256556277794178880045074,664705755300511470010586741275164686,1329400882831384013144190459003863054,1329319753192969444779170876664938518,1993933751085427381267107601870585878,1994014880723841987984832188431564822,
  1994096010362256594702556774992543766,1994177140000671201420281361553522710,2658791137893129137908218086759170070,664705814731304762265809751757619218,664705814731304762265809750683877390,1329400942262177305399413468412575758,664705814731304800978776336816504854,664786944369719407696500923377483798,
  1329400942262177344184437648583131158,664695295910060699063898472288681998,664695295910060737988342925884489750,664695276100602218858576018923388946,664695276100602257710962877944397846,664705854350221722676419475189858322,1329400981881094265810023192918556690,664705854350221722676419474116116494,
  1329400981881094265810023191844814862,1329319852242679697733242781750624278,1329400981881094304450967368311603222,664695256291143738653288749393313810,664695256291143777721813206156017686,664695236481685258447966295491149842,664695236481685258447966294954278926,664695236481685297444433158215925782]
private def E136 : List Nat := [
  664705923679699625936098623207047186,1329401051210572169069702340935745554,1994096178741444712203306058664443922,664705983111701844011050609926012946,1329401110642574387144654327654711314,1329319981004159819824443469512933398,664695216672226778242718608379674642,664695216672226817779542659598221334,
  664695196862768298037396154477510674,2,1993842013485623403571253519075868702,2658699400293325121391403976846573594,5447176570135309067116560218237549281310,2658699400293651702548482731725160478,5447841265262839939954877755931649769502,5448505960390370812793195293625750257694,
  5449170655517901685631512831319850745886,5317479910416815294069934035837222938,5449835350645432558469830369013951234078,5317479910417143055818633508127113246,5982175037947687837239566550584885274,5450500045772963431308147906708051722270,5982175037948015894136171202227601438,6646870165478560380409199065332547610,
  5451164740900494304146465444402152210462,6646870165478888732453708896328089630,7311565293009432923578831580080209946,5451829436028025176984782982096252698654,7311565293009761570771246590428577822,7976260420540305466748464094827872282,5452494131155556049823100519790353186846,7976260420540634409088784284529066014,
  8640955548071178009918096609575534618,5453158826283086922661418057484453675038,8640955548071507247406321978629554206,9305650675602050553087729124323196954,5453823521410617795499735595178554163230,9305650675602380085723859672730042398,9970345803132923096257361639070859290,5454488216538148668338053132872654651422,
  9970345803133252924041397366830530590,10635040930663795639426994153818521626,5455152911665679541176370670566755139614,10635040930664125762358935060931018782,11299736058194668182596626668566183962,1329228025496685781942828541459660830,2658618280558430828992745997040975898,5447176489015574177251380137948036071454,
  2658618280558761837368402442211950622,3323394537727717979312453060086824986,5447841265272743464696847750190434746398,3988089665258590522482085574834487322,5448505960400274337535165287884535234590,4652784792789463065651718089582149658,5449170655527805210373482825578635722782,5317479920320335608821350604329811994,
  5449835350655336083211800363272736210974,5317479920320667797788627766912090142,5982175047851208151990983119077474330,5450500045782866956050117900966836699166,5982175047851540636106165461012578334,6646870175382080695160615633825136666,5451164740910397828888435438660937187358,6646870175382413474423703155113066526,
  7311565302912953238330248148572799002,5451829436037928701726752976355037675550,7311565302913286312741240849213554718,7976260430443825781499880663320461338,5452494131165459574565070514049138163742,7976260430444159151058778543314042910,8640955557974698324669513178068123674,5453158826292990447403388051743238651934,
  8640955557975031989376316237414531102,9305650685505570867839145692815786010,5453823521420521320241705589437339140126,9305650685505904827693853931515019294,9970345813036443411008778207563448346,5454488216548052193080023127131439628318,10635040940567315954178410722311110682,1329228035400206096766307093983625246,
  1994004292569493206859913471165825050,5446511875027585244056465883112453308446,3323313417992823686913795080281227290,5447841184153008574831667669900921536542,3988089675162110837197473346308112410,5448505960410177862277099253346301247518,4652784802692983380367105861055774746,5449170655537708735115416791040401735710,
  5317479930223855923536738375803437082,5449835350665239607953734328734502223902,5317479930224192539722593228678103070,5982175057754728466706370890551099418,5450500045792770480792051866428602712094,5982175057755065378040130922778591262,6646870185285601009876003405298761754,5451164740920301353630369404122703200286,
  6646870185285938216357668616879079454,7311565312816473553045635920046424090,5451829436047832226468686941816803688478,7311565312816811054675206310979567646,7976260440347346096215268434794086426,5452494131175363099307004479510904176670,7976260440347683892992744005080055838,8640955567878218639384900949541748762,
  5453158826302893972145322017205004664862,8640955567878556731310281699180544030,9305650695409091182554533464289411098,5453823521430424844983639554899105153054,9305650695409429569627819393281032222,9970345822939963725724165979037073434,5454488216557955717821957092593205641246,10635040950470836268893798493784735770,
  1329228045303726411589785646507589662,1994004302473013521178984475430846490,5446511875037488768798003531807010717726,2658699430003886064780962554406076442,5447176570165019641636753415065338773534,3988008555427216544798815366502514714,5448505879290442972411919173056788037662,4652784812596503695046464835510435866,
  5449170655547612259857314727705148784670,5317479940127376238216097350258098202,5449835350675143132695632265399249272862,5317479940127717281620529893425152030,5982175067658248781385729865005760538,5450500045802674005533949803093349761054,5982175067658590119938067587525640222,6646870195189121324555362379753422874]
private def E137 : List Nat := [
  5451164740930204878372267340787450249246,6646870195189462958255605281626128414,7311565322719993867724994894501085210,5451829436057735751210584878481550737438,7311565322720335796573142975726616606,7976260450250866410894627409248747546,5452494131185266624048902416175651225630,7976260450251208634890680669827104798,
  8640955577781738954064259923996409882,5453158826312797496887219953869751713822,9305650705312611497233892438744072218,5453823521440328369725537491563852202014,9970345832843484040403524953491734554,5454488216567859242563855029257952690206,10635040960374356583573157468239396890,1329228055207246726413264199031554078,
  1994004312376533835498055479695867930,5446511875047392293539541180501568127006,2658699439907406379100033558671097882,5447176570174923166378291063759896182814,3323394567438278922665982840627363866,5447841265302454039217004918221205274654,4652703692861609402647806855704838170,5449170574427877369992134647415635574814,
  5317479950030896552859427527693795354,5449835350685046657437494173266977357854,5317479950031242023482437761153237022,5982175077561769096029060042441457690,5450500045812577530275811710961077846046,5982175077562114861799975455253725214,6646870205092641639198692557189120026,5451164740940108403114129248655178334238,
  6646870205092987700117513149354213406,7311565332623514182368325071936782362,5451829436067639275952446786349278822430,7311565332623860538435050843454701598,7976260460154386725537957586684444698,5452494131195170148790764324043379310622,7976260460154733376752588537555189790,8640955587685259268707590101432107034,
  5453158826322701021629081861737479798814,9305650715216131811877222616179769370,5453823521450231894467399399431580287006,9970345842747004355046855130927431706,5454488216577762767305716937125680775198,10635040970277876898216487645675094042,5455152911705293640144034474819781263390,11299736097808749441386120160422756378,
  1329228065110767041236742751555518494,1994004322280054149817126483960889370,5446511875057295818281078829196125536286,2658699449810926693419104562936119322,5447176570184826691119828712454453592094,3323394577341799236985053844892385306,5447841265312357563958542566915762683934,3988089704872671780514974329829687322,
  5448505960439888436797220392580052811806,5317398830296002260460769547888197658,5449835269565311767572314092977464147998,5982175087465289410636361422858190874,5450500045822481055017637590031786967070,5982175087465639603625854525962846238,6646870214996161953805993937605853210,5451164740950011927855955127725887455262,
  6646870214996512441943392220063334430,7311565342527034496975626452353515546,7311565342527385280260929914163822622,7976260470057907040145258967101177882,1329228075014287356060221304079482910,1994004332183574464136197488225910810,5446511875067199343022616477890682945566,2658699459714447007738175567201140762,
  5447176570194730215861366361149011001374,5447841265322261088700080215610320093214,5448505960449791961538758041274610221086,4652784842307064638327937022013046810,1329228084917807670883699856603447326,1994004342087094778455268492490932250,5446511875077102867764154126585240354846,2658699469617967322057246571466162202,
  5447176570204633740602904009843568410654,3323394597148839865623195853422428186,1329228094821327985707178409127411742,1994004351990615092774339496755953690,1329228104724848300530656961651376158,1994004361894135407093410501020975130,5446511875096909917247229423974355173406,2658699489425007950695388579996205082,
  1329228124531888930177614066699304990,1994004381701176035731552509551018010,664614027605436778876587015013498910,2658537150921225147626261791687933978,5447176407885937033551073741406776459294,2658537150921618137062005900952338462,3323394537728926905132129374655578138,5447841265272744735603727514169096929310,
  3988089665259799448301761889403240474,5448505960400275608442045051863197417502,4652784792790671991471394404150902810,5449170655527806481280362589557297905694,5317479920321544534641026918898565146,5449835350655337354118680127251398393886,5317479920321938704668391745574273054,5982175047852417077810659433646227482,
  5450500045782868226956997664945498882078,5982175047852811542985929439674761246,6646870175383289620980291948393889818,5451164740910399099795315202639599370270,6646870175383684381303467133775249438,7311565302914162164149924463141552154,5451829436037929972633632740333699858462,7311565302914557219621004827875737630,
  7976260430445034707319556977889214490,5452494131165460845471950278027800346654,7976260430445430057938542521976225822,8640955557975907250489189492636876826,5453158826292991718310267815721900834846,8640955557976302896256080216076714014,9305650685506779793658822007384539162,5453823521420522591148585353416001323038,
  9305650685507175734573617910177202206,9970345813037652336828454522132201498,5454488216548053463986902891110101811230,9970345813038048572891155604277690398,10635040940568524879998087036879863834,5455152911675584336825220428804202299422,10635040940568921411208693298378178590,11299736068099397423167719551627526170]
private def E138 : List Nat := [
  664614037508957093700065567537463326,1993923162932287525493429265812783130,5446511793897948100356159486571193696286,1993923162932684942147751065369575454,3323313417994032612733471394849980442,5447841184153009845738547433879583719454,3988089675163319763017149660876865562,5448505960410179133183979017324963430430,
  4652784802694192306186782175624527898,5449170655537710006022296555019063918622,5317479930225064849356414690372190234,5449835350665240878860614092713164406814,5317479930225463446602357207340285982,5982175057755937392526047205119852570,5450500045792771751698931630407264895006,5982175057756336284919894901440774174,
  6646870185286809935695679719867514906,5451164740920302624537249168101365383198,6646870185287209123237432595541262366,7311565312817682478865312234615177242,5451829436047833497375566705795465871390,7311565312818081961554970289641750558,7976260440348555022034944749362839578,5452494131175364370213884243489566359582,
  7976260440348954799872507983742238750,8640955567879427565204577264110501914,5453158826302895243052201781183666847774,8640955567879827638190045677842726942,9305650695410300108374209778858164250,5453823521430426115890519318877767335966,9305650695410700476507583371943215134,9970345822941172651543842293605826586,
  5454488216557956988728836856571867824158,9970345822941573314825121066043703326,10635040950472045194713474808353488922,5455152911685487861567154394265968312350,11299736078002917737883107323101151258,664614047412477408523544120061427742,1993923172835807839812500270077804570,5446511793907851625097697135265751105566,
  1993923172836209683685399759926984734,2658699430005094990600638868974829594,5447176570165020912543633179044000956446,3988008555428425470618491681071267866,5448505879290444243318798937035450220574,4652784812597712620866141150079189018,5449170655547613530764194491683810967582,5317479940128585164035773664826851354,
  5449835350675144403602512029377911455774,5317479940128988188500293872087334942,5982175067659457707205406179574513690,5450500045802675276440829567072011943966,5982175067659861026817831566187823134,6646870195190330250375038694322176026,5451164740930206149279147104766112432158,6646870195190733865135369260288311326,
  7311565322721202793544671209069838362,5451829436057737022117464642460212920350,7311565322721606703452906954388799518,7976260450252075336714303723817500698,5452494131185267894955782180154313408542,7976260450252479541770444648489287710,8640955577782947879883936238565163034,5453158826312798767794099717848413896734,
  8640955577783352380087982342589775902,9305650705313820423053568753312825370,5453823521440329640632417255542514384926,9305650705314225218405520036690264094,9970345832844692966223201268060487706,5454488216567860513470734793236614873118,9970345832845098056723057730790752286,10635040960375565509392833782808150042,
  5455152911695391386309052330930715361310,11299736087906438052562466297555812378,664614057315997723347022672585392158,1993923182739328154131571274342826010,5446511793917755149839234783960308514846,1993923182739734425223048454484394014,2658699439908615304919709873239851034,5447176570174924437285170827738558365726,
  3323394567439487848485659155196117018,5447841265302455310123884682199867457566,4652703692862818328467483170273591322,5449170574427878640899014411394297757726,5317479950032105478679103842262548506,5449835350685047928344373937245639540766,5317479950032512930362201739815419934,5982175077562978021848736357010210842,
  5450500045812578801182691474939740028958,5982175077563385768679739433915908126,6646870205093850565018368871757873178,5451164740940109674021009012633840517150,6646870205094258606997277128016396318,7311565332624723108188001386505535514,5451829436067640546859326550327941005342,7311565332625131445314814822116884510,
  7976260460155595651357633901253197850,5452494131195171419697644088022041493534,7976260460156004283632352516217372702,8640955587686468194527266416000860186,5453158826322702292535961625716141981726,8640955587686877121949890210317860894,9305650715217340737696898930748522522,5453823521450233165374279163410242469918,
  9305650715217749960267427904418349086,9970345842748213280866531445496184858,5454488216577764038212596701104342958110,10635040970279085824036163960243847194,5455152911705294911050914238798443446302,11299736097809958367205796474991509530,664614067219518038170501225109356574,1993923192642848468450642278607847450,
  5446511793927658674580772432654865924126,1993923192643259166760697149041803294,2658699449812135619238780877504872474,5447176570184827962026708476433115775006,3323394577343008162804730159461138458,5447841265312358834865422330894424866846,3988089704873880706334650644398440474,5448505960439889707704100156558714994718,
  5317398830297211186280445862456950810,5449835269565313038479193856956126330910,5982175087466498336456037737426944026,5450500045822482325924517354010449149982,5982175087466910510505618504625029150,6646870214997370879625670252174606362,5451164740950013198762834891704549638174,6646870214997783348823156198725517342]
private def E139 : List Nat := [
  7311565342528243422795302766922268698,5451829436077544071601152429398650126366,7311565342528656187140693892826005534,7976260470059115965964935281669931034,5452494131205074944439469967092750614558,8640955597589988509134567796417593370,5453158826332605817277787504786851102750,8640955597590401863775769281026981918,
  9305650725120861052304200311165255706,5453823521460136690116105042480951590942,9305650725121274702093306975127470110,9970345852651733595473832825912918042,5454488216587667562954422580175052079134,10635040980182606138643465340660580378,664614077123038352993979777633320990,1993923202546368782769713282872868890,
  5446511793937562199322310081349423333406,1993923202546783908298345843599212574,2658699459715655933557851881769893914,5447176570194731486768246125127673184286,3323394587246528477123801163726159898,5447841265322262359606959979588982276126,3988089714777401020653721648663461914,5448505960449793232445637805253272403998,
  4652784842308273564147613336581799962,5449170655577324105284279602120543567902,5982093967731604044057379757621346330,5450499964702747436059337273720935940126,6646870224900891194196942835572375578,5451164740959916723504624741978239795230,7311565352431763737366575350320037914,664614087026558667817458330157285406,
  1993923212449889097088784287137890330,5446511793947465724063847730043980742686,2658699469619176247876922886034915354,5447176570204635011509783773822230593566,3323394597150048791442872167991181338,5447841265332165884348497628283539685406,3988089724680921334972792652928483354,5448505960459696757187175453947829813278,
  4652784852211793878466684340846821402,5449170655587227630025817250815100977182,5317479979742666421924547231746195482,664614096930078982640936882681249822,1993923222353409411407855291402911770,5446511793957369248805385378738538151966,2658699479522696562195993890299936794,5447176570214538536251321422516788002846,
  3323394607053569105761943172256202778,664614106833599297464415435205214238,1993923232256929725726926295667933210,5446511793967272773546923027433095561246,2658699489426216876515064894564958234,5447176570224442060992859071211345412126,3323394616957089420081014176521224218,5447841265351972933831572925672654503966,
  3988089744487961963610934661458526234,5448505960479503806670250751336944631838,4652784872018834507104826349376864282,664614136544160241934851092777107486,1993923261967490668684139308462997530,664614037510166026545295615947014174,1329309165041038514861144867583655962,5445847179900056908899368712146765611038,
  1329309165041493485356976640941490206,3323232288356826931403015978462838810,5447841103023372697611058488436997619742,3988089675164528688836821569346043930,5448505960410180399663640199207233650718,3988089675164984249628463701409529886,4652784802695401232006454084093706266,5449170655537711272501957736901334138910,
  5317479930226273775176086598841368602,5449835350665242145340275274595434627102,5317479930226729926263539089610506270,5982175057757146318345719113589030938,5450500045792773018178592812289535115294,5982175057757602764581076783710994462,6646870185288018861515351628336693274,5451164740920303891016910349983635603486,
  6646870185288475602898614477811482654,7311565312818891404684984143084355610,5451829436047834763855227887677736091678,7311565312819348441216152171911970846,7976260440349763947854616657832017946,5452494131175365636693545425371836579870,7976260440350221279533689866012459038,8640955567880636491024249172579680282,
  5453158826302896509531862963065937068062,8640955567881094117851227560112947230,9305650695411509034193881687327342618,5453823521430427382370180500760037556254,9305650695411966956168765254213435422,9970345822942381577363514202075004954,5454488216557958255208498038454138044446,9970345822942839794486302948313923614,
  10635040950473254120533146716822667290,5455152911685489128046815576148238532638,10635040950473712632803840642414411806,11299736078004126663702779231570329626,664614047413686341368774168470978590,1329309174944558829180215871848677402,5445847179909960433640906360841323020318,1329309174945018226894625335498899486,
  2658618300367889309270183452587687962,5447176489035383764416144233601414856734,3988008555429634396438163589540446234,5448505879290445509798460118917720440862,3988008555430094384448383411896320030,4652784812598921546685813058548367386,5449170655547614797243855673566081187870,5317479940129794089855445573296029722,
  5449835350675145670082173211260181676062,5317479940130254668161475754357555230,5982175067660666633025078088043692058,5450500045802676542920490748954282164254,5982175067661127506479013448458043422,6646870195191539176194710602791354394,5451164740930207415758808286648382652446,6646870195192000344796551142558531614,
  7311565322722411719364343117539016730,5451829436057738288597125824342483140638,7311565322722873183114088836659019806,7976260450253284262533975632286679066,5452494131185269161435443362036583628830,7976260450253746021431626530759507998,8640955577784156805703608147034341402,5453158826312800034273760899730684117022]
private def E140 : List Nat := [
  8640955577784618859749164224859996190,9305650705315029348873240661782003738,5453823521440330907112078437424784605214,9305650705315491698066701918960484382,9970345832845901892042873176529666074,5454488216567861779950395975118885093406,9970345832846364536384239613060972574,10635040960376774435212505691277328410,
  5455152911695392652788713512812985581598,11299736087907646978382138206024990746,664614057317206656192252720994943006,1329309184848079143499286876113698842,5445847179919863958382444009535880429598,1329309184848542968432274030056308766,5447176489045287289157681882295972266014,3323394567440696774305331063665295386,
  5447841265302456576603545864082137677854,3323394567441161189534128576313557022,4652703692864027254287155078742769690,5449170574427879907378675593276567978014,5317479950033314404498775750731726874,5449835350685049194824035119127909761054,5317479950033779410023383622085640222,5982175077564186947668408265479389210,
  5450500045812580067662352656822010249246,5982175077564652248340921316186128414,6646870205095059490838040780227051546,5451164740940110940500670194516110737438,6646870205095525086658459010286616606,7311565332625932034007673294974713882,5451829436067641813338987732210211225630,7311565332626397924975996704387104798,
  7976260460156804577177305809722376218,5452494131195172686177305269904311713822,7976260460157270763293534398487592990,8640955587687677120346938324470038554,5453158826322703559015622807598412202014,8640955587688143601611072092588081182,9305650715218549663516570839217700890,5453823521450234431853940345292512690206,
  9305650715219016439928609786688569374,9970345842749422206686203353965363226,5454488216577765304692257882986613178398,9970345842749889278246147480789057566,10635040970280294749855835868713025562,5455152911705296177530575420680713666590,11299736097811167293025468383460687898,664614067220726971015731273518907422,
  1329309194751599457818357880378720282,5445847179929767483123981658230437838878,1329309194752067709969922724613718046,2658618320174929937908325461117730842,5447176489055190813899219530990529675294,3323394577344217088624402067930316826,5447841265312360101345083512776695087134,3988089704875089632154322552867618842,
  5448505960439890974183761338440985215006,5317398830298420112100117770926129178,5449835269565314304958855038838396551198,5982175087467707262275709645896122394,5450500045822483592404178535892719370270,5982175087468176990166800386895249438,6646870214998579805445342160643784730,5451164740950014465242496073586819858462,
  6646870214999049828484338080995737630,7311565342529452348614974675391447066,5451829436077545338080813611280920346654,7311565342529922666801875775096225822,7976260470060324891784607190139109402,5452494131205076210919131148975020834846,7976260470060795505119413469196714014,8640955597591197434954239704886771738,
  5453158826332607083757448686669121323038,8640955597591668343436951163297202206,9305650725122069978123872219634434074,5453823521460137956595766224363221811230,9970345852652942521293504734382096410,5454488216587668829434083762057322299422,10635040980183815064463137249129758746,664614077124247285839209826042871838,
  1329309204655119772137428884643741722,5445847179939671007865519306924995248158,1329309204655592451507571419171127326,2658618330078450252227396465382752282,5447176489065094338640757179685087084574,3323394587247737402943473072195338266,5447841265322263626086621161471252496414,3988089714778609946473393557132640282,
  5448505960449794498925298987135542624286,4652784842309482489967285245050978330,5449170655577325371763940784002813788190,5982093967732812969877051666090524698,5450499964702748702538998455603206160414,6646870224902100120016614744041553946,5451164740959917989984285923860510015518,7311565352432972663186247258789216282,
  5451829436087448862822603461554610503710,7976260479963845206355879773536878618,5452494131214979735660920999248710991902,8640955607494717749525512288284540954,5453158826342510608499238536942811480094,9305650735025590292695144803032203290,5453823521470041481337556074636911968286,9970345862556462835864777317779865626,
  664614087027767600662688378566836254,1329309214558640086456499888908763162,5445847179949574532607056955619552657438,1329309214559117193045220113728536606,2658618339981970566546467469647773722,5447176489074997863382294828379644493854,3323394597151257717262544076460359706,5447841265332167150828158810165809905694,
  3988089724682130260792464561397661722,664614096931287915486166931090800670,1329309224462160400775570893173784602,664614106834808230309645483614765086,1329309234365680715094641897438806042,5445847179969381582090132253008667475998,2658618359789011195184609478177816602,664614116738328545133124036138729502,
  1329309244269201029413712901703827482,5445847179979285106831669901703224885278,2658618369692531509503680482442838042,5447176489104708437606907774463316721694,3323394626861818660219757089255424026,5447841265361877725052771756249482133534,3988089754392691203749677574192726042,5448505960489408597891449581913772261406]
private def E141 : List Nat := [
  4652784881923563747243569262111064090,5449170655616939470730091378781043425310,5317480009454436290701432153010438170,5449835350744470343568697146851295625246,5982175136985308834123266246890848282,5450500045872001216407266886124528861214,6646870264516181377509071543752294426,664614126641848859956602588662693918,
  1329309254172721343732783905968848922,664614136545369174780081141186658334,1329309264076241658051854910233870362,664614047414895273673572261596069918,1329309174945767754999834995706658842,5445847179909961695693348912248689655838,1329309174946280279337176742865535006,5446511875037492568532134881478641319966,
  3987927425792428715143736962119204890,5448505798160808357243788624573807853598,3987927425792941829776889067983732766,4652784812600130472505480560917970970,5449170655547616059296298273351959445534,4652784812600643882286537846135324702,5317479940131003015675113075665633306,5449835350675146932134615811046059933726,
  5317479940131516720604075540235812894,5982175067661875558844745590413295642,5450500045802677804972933348740160421918,5982175067662389558921613234336301086,6646870195192748102014378105160957978,5451164740930208677811250886434260910110,6646870195193262397239150928436789278,7311565322723620645184010619908620314,
  5451829436057739550649568424128361398302,7311565322724135235556688622537277470,7976260450254493188353643134656282650,5452494131185270423487885961822461886494,7976260450255008073874226316637765662,8640955577785365731523275649403944986,5453158826312801296326203499516562374686,8640955577785880912191764010738253854,
  9305650705316238274692908164151607322,5453823521440332169164521037210662862878,9305650705316753750509301704838742046,9970345832847110817862540678899269658,5454488216567863042002838574904763351070,9970345832847626588826839398939230238,10635040960377983361032173193646931994,5455152911695393914841156112598863839262,
  10635040960378499427144377093039718430,11299736087908855904201805708394594330,664614057318415588497050814120034334,1329309184849288069318905999971680282,5445847179919865220434886560943247065118,1329309184849805020874825437422944286,1994004312380160612956970050570518554,5446511875047396093273672530173198729246,
  3323313437803491093010904436244054042,5447841184172819424048874369738225090590,3323313437804008634862634232400969758,4652703692865236180106822581112373274,5449170574427881169431118193062446235678,4652703692865754017106457556622114846,5317479950034523330318443253101330458,5449835350685050456876477718913788018718,
  5317479950035041462465983407963897886,5982175077565395873488075767848992794,5450500045812581329714795256607888506910,5982175077565914300783521102064386078,6646870205096268416657708282596655130,5451164740940112202553112794301988995102,6646870205096787139101058796164874270,7311565332627140959827340797344317466,
  5451829436067643075391430331996089483294,7311565332627659977418596490265362462,7976260460158013502996973312091979802,5452494131195173948229747869690189971486,7976260460158532815736134184365850654,8640955587688886046166605826839642138,5453158826322704821068065407384290459678,8640955587689405654053671878466338846,
  9305650715219758589336238341587304474,5453823521450235693906382945078390947870,9305650715220278492371209572566827038,9970345842750631132505870856334966810,5454488216577766566744700482772491436062,9970345842751151330688747266667315230,10635040970281503675675503371082629146,5455152911705297439583018020466591924254,
  11299736097812376218845135885830291482,664614067221935903320529366643998750,1329309194752808383637977004236701722,5445847179929768745176424209637804474398,1329309194753329762412474131980353566,1994004322283680927276041054835539994,5446511875057299618015210178867756138526,3323313447707011407329975440509075482,
  5447841184182722948790412018432782499870,3323313447707533376400282926958379038,3988089704876298557973990055237222426,5448505960439892236236203938226863472670,3988089704876820822192202721039351838,5317398830299629037919785273295732762,5449835269565315567011297638624274808862,5982175087468916188095377148265725978,
  5450500045822484854456621135678597627934,5982175087469439042609400172773507102,6646870214999788731265009663013388314,5451164740950015727294938673372698116126,6646870215000311880926937866873995294,7311565342530661274434642177761050650,5451829436077546600133256211066798604318,7311565342531184719244475560974483486,
  7976260470061533817604274692508712986,5452494131205077472971573748760899092510,7976260470062057557562013255074971678,8640955597592406360773907207256375322,5453158826332608345809891286454999580702,8640955597592930395879550949175459870,9305650725123278903943539722004037658,5453823521460139218648208824149100068894,
  9970345852654151447113172236751699994,5454488216587670091486526361843200557086,10635040980185023990282804751499362330,5455152911715200964324843899537301045278,11299736107715896533452437266247024666,664614077125456218144007919167963166,1329309204656328697957048008501723162,5445847179939672269917961858332361883678]
private def E142 : List Nat := [
  1329309204656854503950122826537762846,1994004332187201241595112059100561434,5446511875067203142756747827562313547806,3323313457610531721649046444774096922,5447841184192626473531949667127339909150,3323313457611058117937931621515788318,3988089714779818872293061059502243866,5448505960449795760977741586921420881950,
  3988089714780345563729851415596761118,4652784842310691415786952747420581914,5449170655577326633816383383788692045854,4652784842311218402371648282867925022,5982093967734021895696719168460128282,5450499964702749964591441055389084418078,6646870224903309045836282246411157530,5451164740959919252036728523646388273182,
  7311565352434181589005914761158819866,5451829436087450124875046061340488761374,7311565352434709461034325834664640542,7976260479965054132175547275906482202,5452494131214980997713363599034589249566,7976260479965582299351863528765128734,8640955607495926675345179790654144538,5453158826342511870551681136728689737758,
  8640955607496455137669401222865616926,9305650735026799218514812305401806874,5453823521470042743389998674422790225950,9970345862557671761684444820149469210,664614087028976532967486471691927582,1329309214559849012276119012766744602,5445847179949575794659499507026919292958,1994004342090721555914183063365582874,
  5446511875077106667498285476256870957086,3323313467514052035968117449039118362,5447841184202529998273487315821897318430,3988089724683339186612132063767265306,5448505960459699285719279235615978291230,3988089724683870305267500110154170398,4652784852214211730106023751685603354,5449170655587230158557921032483249455134,
  5317479979745084273563886642584977434,5449835350714761031396526800553501655070,6646789105168414753437624266605559834,5451164659840184362171548443356875063326,7311565362337701903541158547537625114,5451829436097353649616799882817159954462,7311565362338234202788147311335833630,7976260489868574446710791062285287450,
  5452494131224884522455117420511260442654,7976260489869107041105685005436321822,8640955617399446989880423577032949786,5453158826352415395293434958205360930846,8640955617399979879423222699536810014,9305650744930319533050056091780612122,5453823521479946268131752495899461419038,9970345872461192076219688606528274458,
  664614096932496847790965024215891998,1329309224463369326595190017031766042,5445847179959479319401037155721476702238,1994004351994241870233254067630604314,5446511875087010192239823124951428366366,3323313477417572350287188453304139802,5447841184212433523015024964516454727710,3988089734586859500931203068032286746,
  5448505960469602810460816884310535700510,4652784862117732044425094755950624794,5449170655597133683299458681177806864414,5317479989648604587882957646849998874,5449835350724664556138064449248059064350,5982175117179477131304791740730408986,5450500045852195428976634188521292300318,7311484242602807611142500567732027418,
  664614106836017162614443576739856414,1329309234366889640914261021296787482,5445847179969382844142574804416034111518,1994004361897762184552325071895625754,5446511875096913716981360773645985775646,3323313487321092664606259457569161242,5447841184222337047756562613211012136990,3988089744490379815250274072297308186,
  5448505960479506335202354533005093109790,4652784872021252358744165760215646234,5449170655607037208040996329872364273694,5449835350734568080879602097942616473630,5450500045862098953718171837215849709598,6646870254613869989009668041856876570,664614116739537477437922129263820830,1329309244270409955233332025561808922,
  5445847179979286368884112453110591520798,1329309244270953470100717604767399966,1994004371801282498871396076160647194,5446511875106817241722898422340543184926,3323313497224612978925330461834182682,5447841184232240572498100261905569546270,3988089754393900129569345076562329626,5448505960489409859943892181699650519070,
  3988089754394444529880446193826398238,4652784881924772673063236764480667674,5449170655616940732782533978566921682974,5317480009455645216521099655380041754,5449835350744471605621139746637173882910,5982175136986517759942933749260451866,5450500045872002478459709485910407118878,6646870264517390303328739046121898010,
  5451164740999533351298243196386621390878,7311565392048262846678515545964380186,664614126643057792261400681787785246,1329309254173930269552403029826830362,5445847179989189893625650101805148930078,1994004381704802813190467080425668634,664614156353618736731836339359678494,1329309283884491212509616042621894682,
  5445847180018900467850263047888821157918,1994004411415363756147680093220732954,664614057319624520261416951960666142,1329309184850496995138525115776598042,5445847179919866478060110534652268249118,1329309184851062646098799146444128286,1994004312381369538776589166375436314,5446511875047397350898896503882219913246,
  2658699439912242082378620021908799514,5447176570174928223737646439917106102302,2658699439912808323634704411281981470,4652622563228030498848424742657032218,5449170493298244012449264149817207160862,4652622563228597035252414311383040030,5317479950035732256138106349371359258,5449835350685051714501701736603274313758]
private def E143 : List Nat := [
  5317479950036299087690001097450192926,5982175077566604799307738864119021594,5450500045812582587340019274297374801950,5982175077567171926007538791550681118,6646870205097477342477371378866683930,5451164740940113460178336811991475290142,6646870205098044764325076485651169310,7311565332628349885647003893614346266,
  5451829436067644333016654349685575778334,7311565332628917602642614179751657502,7976260460159222428816636408362008602,5452494131195175205854971887379676266526,7976260460159790440960151873852145694,8640955587690094971986268923109670938,5453158826322706078693289425073776754718,8640955587690663279277689567952633886,
  9305650715220967515155901437857333274,5453823521450236951531606962767877242910,9305650715221536117595227262053122078,9970345842751840058325533952604995610,5454488216577767824369924500461977731102,9970345842752408955912764956153610270,10635040970282712601495166467352657946,5455152911705298697208242038156078219294,
  10635040970283281794230302650254098462,11299736097813585144664798982100320282,664614067223144835084895504484630558,1329309194754017309457596120041619482,5445847179929770002801648183346825658398,1329309194754587387636447841001537566,1994004322284889853095660170640457754,5446511875057300875640434152576777322526,
  2658699449815762396697691026173820954,5447176570184831748479184088611663511582,2658699449816333065172353105839390750,3988008575239092876715592216781881370,5448505879310255079254349894981624397854,3988008575239663840338159475800277022,5317398830300837963739448369565761562,5449835269565316824636521656313761103902,
  5317398830301409222509920807936983070,5982175087470125113915040244535754778,5450500045822486112081845153368083922974,5982175087470696667833417862259802142,6646870215000997657084672759283417114,5451164740950016984920162691062184411166,6646870215001569506150955556360290334,7311565342531870200254305274031079450,
  5451829436077547857758480228756284899358,7311565342532442344468493250460778526,7976260470062742743423937788778741786,5452494131205078730596797766450385387550,7976260470063315182786030944561266718,8640955597593615286593570303526404122,5453158826332609603435115304144485875742,8640955597594188021103568638661754910,
  9305650725124487829763202818274066458,5453823521460140476273432841838586363934,9305650725125060859421106332762243102,9970345852655360372932835333021728794,5454488216587671349111750379532686852126,9970345852655933697738644026862731294,10635040980186232916102467847769391130,5455152911715202221950067917226787340318,
  10635040980186806536056181720963219486,11299736107717105459272100362517053466,664614077126665149908374057008594974,1329309204657537623776667124306640922,5445847179939673527543185832041383067678,1329309204658112129174096535558946846,1994004332188410167414731174905479194,5446511875067204400381971801271334731806,
  2658699459719282711016762030438842394,5447176570194735273220721737306220920862,2658699459719857806710001800396800030,3988008585142613191034663221046902810,5448505879320158603995887543676181807134,3988008585143188581875808170357686302,4652784842311900341606615843690610714,5449170655577327891441607401478178340894,
  4652784842312476027595665972354220062,5982093967735230821516382264730157082,5450499964702751222216665073078570713118,6646870224904517971655945342681186330,5451164740959920509661952541335874568222,6646870224905094247940805830050447390,7311565352435390514825577857428848666,5451829436087451382500270079029975056414,
  7311565352435967086258343524150935582,7976260479966263057995210372176511002,5452494131214982255338587616724075544606,7976260479966839924575881218251423774,8640955607497135601164842886924173338,5453158826342513128176905154418176032798,8640955607497712762893418912351911966,9305650735028008144334475401671835674,
  5453823521470044001015222692112276520990,9305650735028585601210956606452400158,9970345862558880687504107916419498010,5454488216597574873853540229806377009182,9970345862559458439528494300552888350,10635040990089753230673740431167160346,5455152911725105746691857767500477497374,11299736117620625773843372945914822682,
  664614087030185464731852609532559390,1329309214561057938095738128571662362,5445847179949577052284723480735940476958,1994004342091930481733802179170500634,5446511875077107925123509449965892141086,2658699469622803025335833034703863834,5447176570204638797962259386000778330142,3988008595046133505353734225311924250,
  5448505879330062128737425192370739216414,3988008595046713323413456864915095582,4652784852215420655925686847955632154,5449170655587231416183145050172735750174,4652784852216000769133314666911629342,5317479979746293199383549738855006234,5449835350714762289021750818242987950110,6646789105169623679257287362875588634,
  5451164659840185619796772461046361358366,7311565362338910829360821643807653914,5451829436097354907242023900506646249502,7311565362339491828012165000822128670,7976260489869783372530454158555316250,5452494131224885780080341438200746737694,7976260489870364666329702694922616862,8640955617400655915700086673302978586]
private def E144 : List Nat := [
  5453158826352416652918658975894847225886,8640955617401237504647240389023105054,9305650744931528458869719188050640922,5453823521479947525756976513588947714078,9305650744932110342964778083123593246,9970345872462401002039351702798303258,664614096933705779555331162056523806,1329309224464578252414809132836683802,
  5445847179959480577026261129430497886238,1994004351995450796052873183435522074,5446511875087011449865047098660449550366,2658699479526323339654904038968885274,5447176570214542322703797034695335739422,3988008604949653819672805229576945690,5448505879339965653478962841065296625694,4652784862118940970244757852220653594,
  5449170655597134940924682698867293159454,4652784862119525510670963361469038622,5317479989649813513702620743120027674,5449835350724665813763288466937545359390,5982175117180686057124454837000437786,664614106837226094378809714580488222,1329309234368098566733880137101705242,5445847179969384101767798778125055295518,
  1994004361898971110371944187700543514,5446511875096914974606584747355006959646,2658699489429843653973975043233906714,5447176570224445847445334683389893148702,3988008614853174133991876233841967130,5448505879349869178220500489759854034974,5449170655607038465666220347561850568734,5317479999553333828021691747385049114,
  5449835350734569338504826115632102768670,5450500045862100211343395854905336004638,6646870254615078914829331138126905370,664614116740746409202288267104452638,1329309244271618881052951141366726682,5445847179979287626509336426819612704798,1994004371802491424691015191965564954,5446511875106818499348122396049564368926,
  2658699499333363968293046047498928154,5447176570234349372186872332084450557982,3988008624756694448310947238106988570,5448505879359772702962038138454411444254,5449170655616941990407757996256407978014,5449835350744472863246363764326660177950,5450500045872003736084933503599893413918,6646870264518599229148402142391926810,
  5451164740999534608923467214076107685918,7311565392049471772498178642234408986,664614126644266724025766819628417054,1329309254175139195372022145631748122,664614156354827668496202477200310302,1329309283885700138329235158426812442,664614067224353766308829687040802846,1329309194755226235277215227793473562,
  5445847179929771255999653579357501390878,1329309194755840585641843851677270046,1994004322286098778915279278392311834,5446511875057302128838439548587453055006,2658699449816971322517310133925675034,5447176570184833001677189484622339244062,2658699449817586263177749116515123230,3323394577347843866083307794393563162,
  5447841265312363874515903387462159958046,3323394577348459101891651956335837214,5317317700663632282517079320076320794,5449835188435679663227485064167195541534,5317317700664247813473328661371420702,5982175087471334039734698934706208794,5450500045822487365279850588961178255390,5982175087471949865838853455354134558,
  6646870215002206582904331449453871130,5451164740950018238118168126655278743582,6646870215002822704156391149454622750,7311565342533079126073963964201533466,5451829436077549110956485664349379231774,7311565342533695542473928843555110942,7976260470063951669243596478949195802,5452494131205079983794803202043479719966,
  7976260470064568380791466537655599134,8640955597594824212413228993696858138,5453158826332610856633120739737580208158,8640955597595441219109004231756087326,9305650725125696755582861508444520474,5453823521460141729471438277431680696350,9305650725126314057426541925856575518,9970345852656569298752494023192182810,
  5454488216587672602309755815125781184542,9970345852657186895744079619957063710,10635040980187441841922126537939845146,5455152911715203475148073352819881672734,10635040980188059734061617314057551902,11299736107718314385091759052687507482,664614077127874081132308239564767262,1329309204658746549596286232058495002,
  5445847179939674780741191228052058800158,1329309204659365327179492546234679326,1994004332189619093234350282657333274,5446511875067205653579977197282010464286,2658699459720491636836381138190696474,5447176570194736526418727133316896653342,2658699459721111004715397811072532510,3323394587251364180402378798658584602,
  5447841265322267399257441036156717367326,3323394587251983843429300650893246494,4652703712674694660384246794201169946,5449170574447690730032570809331612778526,4652703712675314618559073825788657694,5982093967736439747336040954900611098,5450499964702752475414670508671665045534,5982093967737060000658773165840924702,
  6646870224905726897475604032851640346,5451164740959921762859957976928968900638,6646870224906347445946241423144779806,7311565352436599440645236547599302682,5451829436087452635698275514623069388830,7311565352437220284263779117245267998,7976260479967471983814869062346965018,5452494131214983508536593052317169877022,
  7976260479968093122581316811345756190,8640955607498344526984501577094627354,5453158826342514381374910590011270365214,8640955607498965960898854505446244382,9305650735029217070154134091842289690,5453823521470045254213228127705370853406,9305650735029838799216392199546732574,9970345862560089613323766606589952026]
private def E145 : List Nat := [
  5454488216597576127051545665399471341598,9970345862560711637533929893647220766,10635040990090962156493399121337614362,5455152911725106999889863203093571829790,10635040990091584475851467587747708958,11299736117621834699663031636085276698,664614087031394395955786792088731678,1329309214562266863915357236323516442,
  5445847179949578305482728876746616209438,1994004342093139407553421286922354714,5446511875077109178321514845976567873566,2658699469624011951155452142455717914,5447176570204640051160264782011454062622,2658699469624635746253046505629941790,3323394597154884494721449802923606042,5447841265332170923998978684851274776606,
  3323394597155508584966949345450655774,4652703722578214974703317798466191386,5449170574457594254774108458026170187806,4652703722578839360096722520346066974,5317479979747502125203208429025460250,5449835350714763542219756253836082282526,6646789105170832605076946053046042650,5451164659840186872994777896639455690782,
  7311565362340119755180480333978107930,5451829436097356160440029336099740581918,7311565362340745026017600593916461086,7976260489870992298350112848725770266,5452494131224887033278346873793841070110,7976260489871617864335138288016949278,8640955617401864841519745363473432602,5453158826352417906116664411487941558302,
  9305650744932737384689377878221094938,5453823521479948778954981949182042046494,9970345872463609927859010392968757274,5454488216607479651793299486876142534686,10635040999994482471028642907716419610,5455152911735010524631617024570243022878,11299736127525355014198275422464081946,664614096934914710779265344612696094,
  1329309224465787178234428240588537882,5445847179959481830224266525441173618718,1994004351996659721872492291187376154,5446511875087012703063052494671125282846,2658699479527532265474523146720739354,5447176570214543575901802430706011471902,3323394607058404809040520807188627482,5447841265342074448740516333545832185886,
  3323394607059033326504598040008065054,4652703732481735289022388802731212826,5449170574467497779515646106720727597086,4652703732482364101634371214903476254,5317479989651022439522279433290481690,5449835350724667066961293902530639691806,5982175117181894982944113527170891802,5450500045852197939799863641803872927774,
  7311484242605225462781822354172510234,5451829354977621270574849255810227372062,7976260499774512612849327838085611546,5452494131234790558020064666473493299230,8640955627305385156018960352833273882,5453158826362321430858382204167593787422,9305650754836257699188592867580936218,5453823521489852303696699741861694275614,
  9305650754836888282688006355870154782,9970345882367130242358225382328598554,664614106838435025602743897136660510,1329309234369307492553499244853559322,5445847179969385354965804174135731027998,1994004361900180036191563295452397594,5446511875096916227804590143365682692126,2658699489431052579793594150985760794,
  5447176570224447100643340079400568881182,3323394616961925123359591811453648922,5447841265351977973482053982240389595166,4652703742385255603341459806996234266,5449170574477401304257183755415285006366,4652703742385888843172019909460885534,5317479999554542753841350437555503130,5449835350734570591702831551225197101086,
  5317479999555176288819815719372980254,5982175127085415297263184531435913242,5450500045862101464541401290498430337054,6646870254616287840648989828297359386,5451164740989632337379935000974644609054,6646870254616921965923265468820488222,7976179380039618320450669858280013850,5452494050115055668154884586183980089374,
  8640955637208905470482146545174151194,5453158826372224955600063968050227052574,9305650764739778013651779059921813530,5453823521499755828438381505744327540766,9970345892270650556821411574669475866,664614116741955340426222449660624926,1329309244272827806872570249118580762,5445847179979288879707341822830288437278,
  1994004371803700350510634299717419034,5446511875106819752546127792060240101406,2658699499334572894112665155250782234,5447176570234350625384877728095126290462,3323394626865445437678662815718670362,5447841265361881498223591630934947004446,4652703752288775917660530811261255706,5449170574487304828998721404109842415646,
  4652703752289413584709668604018294814,5317480009458063068160421441820524570,5449835350744474116444369199919754510366,5982175136988935611582255535700934682,5450500045872004989282938939192987746334,6646870264519808154968060832562380826,5451164740999535862121472649669202018334,7311565392050680698317837332404863002,
  5451829436127066734959970331348397326366,8640874517474011178083488565368553498,664614126645475655249701002184589342,1329309254176348121191641253383602202,5445847179989192404448879471524845846558,1994004381707220664829705303982440474,5446511875116723277287665440754797510686,2658699509238093208431736159515803674,
  5447176570244254150126415376789683699742,3323394636768965751997733819983691802,664614136548995970073179554708553758,1329309264079868435510712257648623642,5445847179999095929190417120219403255838,1994004391610740979148776308247461914,5446511875126626802029203089449354919966,2658699519141613522750807163780825114]
private def E146 : List Nat := [
  5447176570254157674867953025484241109022,3323394646672486066316804824248713242,664614146452516284896658107232518174,1329309273983388749829783261913645082,5445847180008999453931954768913960665118,1994004401514261293467847312512483354,5446511875136530326770740738143912329246,2658699529045133837069878168045846554,
  5447176570264061199609490674178798518302,3323394656576006380635875828513734682,5447841265391592072448204577018619232286,4652703781999336860617743824056320026,664614077129082931453578716305752090,5445182484812144498425809531574419554334,664614077129083011815810466836480030,1329309204659955475415905331757285402,
  5445847179939676029511978046364389081118,1329309204660614097966310858564960286,1994004332190828019053969382356123674,5446511875067206902350764015594340745246,1994004332191486936752280088516624414,2658699459721700562656000237889486874,5447176570194737775189513951629226934302,2658699459722359775502216123402813470,
  3323394587252573106221997898357375002,5447841265322268648028227854469047648286,3323394587253232614216118963223527454,3988089714783445649751962363759788058,5448505960449799520866905724113802887198,3988089714784105452893988607978766366,5982012838099234066149700694377070618,5450499883573115309578451367623772995614,
  5982012838099894164439632117948874782,6646870224906935823295258316922519578,5451164740959923011630744830425671270430,6646870224907596216733094919847149598,7311565352437808366464890831670181914,5451829436087453884469062368119771758622,7311565352438469055050632613947637790,7976260479968680909634523346417844250,
  5452494131214984757307379905813872246814,7976260479969341893368170308048125982,8640955607499553452804155861165506586,5453158826342515630145697443507972735006,8640955607500214731685708002148614174,9305650735030425995973788375913168922,5453823521470046502984014981202073223198,9305650735031087570003245696249102366,
  9970345862561298539143420890660831258,5454488216597577375822332518896173711390,9970345862561960408320783390349590558,10635040990092171082313053405408493594,5455152911725108248660650056590274199582,10635040990092833246638321084450078750,11299736117623043625482685920156155930,664614087032603245736625313545256986,
  5445182484822048018740633010126943518750,664614087032603326639289019360444446,1329309214563475789734976336022306842,5445847179949579554253515695058946490398,1329309214564138839503959553122369566,1994004342094348333373040386621145114,5446511875077110427092301664288898154526,1994004342095011678289928783074033694,
  2658699469625220876975071242154508314,5447176570204641299931051600323784343582,2658699469625884517039864817960222750,3323394597156093420541068902622396442,5447841265332172172769765503163605057566,3323394597156757355753767657780936734,3988089724686965964071033368024809498,5448505960459703045608443372808360296478,
  3988089724687630194431637302536175646,5317398850110296444016868168501919770,5449835269585126376383537112788190232606,5317398850110960969525377282366111774,6646789105172041530896600337116921882,5451164659840188121765564750136158060574,6646789105172706351553014630333939742,7311565362341328681000134618048987162,
  5451829436097357409210816189596442951710,7311565362341993796804454090618830878,7976260489872201224169767132796649498,5452494131224888282049133727290543439902,7976260489872866635121991784719319070,8640955617403073767339399647544311834,5453158826352419154887451264984643928094,8640955617403739473439529478819807262,
  9305650744933946310509032162291974170,5453823521479950027725768802678744416286,9305650744934612311757067172920295454,9970345872464818853678664677039636506,5454488216607480900564086340372844904478,10635040999995691396848297191787298842,5455152911735011773402403878066945392670,11299736127526563940017929706534961178,
  664614096936123560019671910784761882,5445182484831951539055456488679467483166,664614096936123641462767571884408862,1329309224466996104054047340287328282,5445847179959483078995053343753503899678,1329309224467663581041608247679778846,1994004351997868647692111390886166554,5446511875087013951833839312983455563806,
  1994004351998536419827577477631442974,2658699479528741191294142246419529754,5447176570214544824672589249018341752862,2658699479529409258577513512517632030,3323394607059613734860139906887417882,5447841265342075697511303151858162466846,3323394607060282097291416352338346014,3988089734590486278390104372289830938,
  5448505960469606570349981021502917705758,3988089734591154935969285997093584926,5317398860013816758335939172766941210,5449835269595029901125074761482747641886,5317398860014485711063025976923521054,5982175117183103908763767811241771034,5450500045852199188570650495300575297566,7311484242606434388601476638243389466,
  5451829354977622519345636109306929741854,7976260499775721538668982122156490778,5452494131234791806790851519970195669022,7976260499776391376839784464371548190,8640955627306594081838614636904153114,5453158826362322679629169057664296157214,8640955627307264215157322158472036382,9305650754837466625008247151651815450]
private def E147 : List Nat := [
  5453823521489853552467486595358396645406,9305650754838137053474859852572524574,9970345882368339168177879666399477786,664614106839643874302718508024266778,5445182484841855059370279967231991447582,664614106839643956286246124408373278,1329309234370516418373118344552349722,5445847179969386603736590992448061308958,
  1329309234371188322579256942237188126,1994004361901388962011182395151187994,5446511875096917476575376961678012973086,1994004361902061161365226172188852254,2658699489432261505613213250684551194,5447176570224448349414126897712899162142,2658699489432934000115162207075041310,3323394616963134049179210911152439322,
  5447841265351979222252840800552719876126,3323394616963806838829065046895755294,3988089744494006592709175376554852378,5448505960479510095091518670197475115038,3988089744494679677506934691650994206,5317398869917337072655010177031962650,5449835269604933425866612410177305051166,5317398869918010452600674671480930334,
  5982175127086624223082838815506792474,5450500045862102713312188143995132706846,5982175127087297898176408489308586014,6646870254617496766468644112368238618,5451164740989633586150721854471346978846,7976179380040827246270324142350893082,5452494050115056916925671439680682459166,8640955637210114396301800829245030426,
  5453158826372226204370850821546929422366,9305650764740986939471433343992692762,664614116743164188585765105263771674,5445182484851758579685103445784515411998,664614116743164271109724676932337694,1329309244274036732692189348817371162,5445847179979290128478128641142618718238,1329309244274713064116905636794597406,
  1994004371804909276330253399416209434,5446511875106821001316914610372570382366,1994004371805585902902874866746261534,2658699499335781819932284254949572634,5447176570234351874155664546407456571422,2658699499336458741652810901632450590,3323394626866654363498281915417460762,5447841265361882746994378449247277285406,
  3323394626867331580366713741453164574,3988089754397526907028246380819873818,5448505960489413619833056318892032524318,3988089754398204419044583386208403486,5317398879820857386974081181296984090,5449835269614836950608150058871862460446,5317398879821535194138323366038339614,5982175136990144537401909819771813914,
  5450500045872006238053725792689690116126,6646870264521017080787715116633260058,5451164740999537110892259503165904388126,7311565392051889624137491616475742234,5451829436127067983730757184845099696158,8640874517475220103903142849439432730,664614126646684502868811702503276570,5445182484861662099999926924337039376414,
  664614126646684585933203229456302110,1329309254177557047011260353082392602,5445847179989193653219666289837176127518,1329309254178237805654554331352006686,1994004381708429590649324403681230874,5446511875116724526058452259067127791646,1994004381709110644440523561303670814,2658699509239302134251355259214594074,
  5447176570244255398897202195102013980702,2658699509239983483190459596189859870,3323394636770174677817352919682482202,5447841265371786271735916097941834694686,3323394636770856321904362436010573854,3988089764301047221347317385084895258,5448505960499317144574593967586589933598,5317398889724377701293152185562005530,
  5449835269624740475349687707566419869726,5982175146893664851720980824036835354,5450500045881909762795263441384247525406,5982175146894347381251705878423404574,6646870274424537395106786120898281498,5451164741009440635633797151860461797406,6646870274425220219785416354637676574,7311565401955409938456562620740763674,
  5451829436136971508472294833539657105438,7976260529486282481770310323564281882,664614136550204817151858299742781466,5445182484871565620314750402889563340830,664614136550204900756681781980266526,1329309264081077361330331357347414042,5445847179999097177961203938531733536798,1329309264081762547192203025909415966,
  1994004391611949904968395407946252314,5446511875126628050799989907761685200926,1994004391612635385978172255861080094,2658699519142822448570426263479615514,5447176570254158923638739843796571389982,2658699519143508224728108290747269150,3323394646673694992136423923947503642,5447841265381689796477453746636392103966,
  3323394646674381063442011130567983134,3988089774204567535666388389349916698,5448505960509220669316131616281147342878,5317398899627898015612223189827026970,5449835269634644000091225356260977279006,5982175156797185166040051828301856794,664614146453725131434904896982286362,5445182484881469140629573881442087305246,
  664614146453725215580160334504230942,1329309273984597675649402361612435482,5445847180009000702702741587226290946078,1329309273985287288729851720466825246,1994004401515470219287466412211273754,5446511875136531575541527556456242610206,2658699529046342762889497267744636954,5447176570264062448380277492491128799262,
  3323394656577215306455494928212525082,5447841265391593321218991395330949513246,3988089784108087849985459393614938138,5448505960519124194057669264975704752158,5317398909531418329931294194092048410,664614156357245445717951494221791258,5445182484891372660944397359994611269662,1329309283888117989968473365877456922]
private def E148 : List Nat := [
  5445847180018904227444279235920848355358,1329309283888812030267500415024234526,1994004411418990533606537416476295194,5446511875146435100283065205150800019486,2658699538949863077208568272009658394,664614087033812171556239943256834074,5445182484822049227670776080398930771998,664614087033812256782359291347697694,
  1329309214564684715554595427668033562,5445847179949580798597083935672931319838,1329309214565383183072200167107199006,1994004342095557259192659478266871834,5446511875077111671435869904902882983966,1994004342096256021858169397058863134,2658699469626429802794690333800235034,5447176570204642544274619840937769173022,
  2658699469627128860608105431945052190,3323394597157302346360687994268123162,5447841265332173417113333743777589887006,3323394597158001699322008271765766174,3988089724688174889890652459670536218,5448505960459704289952011613422345125918,3988089724688874537999877916521005086,4652784852219047433384583730007474202,
  5449170655587235162790653449872034889758,4652784852219747376641714366210768926,6646707975534835849746288865559281690,5451164578710550951502163060186939523102,6646707975535536088151324681115402270,7311565362342537606819784496020291610,5451829436097358653554384460996753358878,7311565362343238140372725490929238046,
  7976260489873410149989417010767953946,5452494131224889526392701998690853847070,7976260489874110978690263185029726238,8640955617404282693159049525515616282,5453158826352420399231019536384954335262,8640955617404983817007800879130214430,9305650744935155236328682040263278618,5453823521479951272069337074079054823454,
  9305650744935856655325338573230702622,9970345872466027779498314555010940954,5454488216607482144907654611773155311646,9970345872466729493642876267331190814,10635040999996900322667947069758603290,5455152911735013017745972149467255799838,10635040999997602331960413961431679006,11299736127527772865837579584506265626,
  664614096937332485839286540496338970,5445182484831952747985599558951454736414,664614096937332571605837843871662110,1329309224468205029873666431933055002,5445847179959484323338621584367488729118,1329309224468907924609848861664608286,1994004351999077573511730482531893274,5446511875087015196177407553597440393246,
  1994004351999780763395818091616272414,2658699479529950117113761338065256474,5447176570214546069016157489632326582302,2658699479530653602145754126502461470,3323394607060822660679758998533144602,5447841265342076941854871392472147296286,3323394607061526440859656966323175454,3988089734591695204209723463935557658,
  5448505960469607814693549262116902535198,3988089734592399279537526611078414366,4652784862122567747703654734272495642,5449170655597138687532191098566592299038,4652784862123272118179363060768178206,5982093987545898227613456339684130842,5450499964722562018307248805351356760094,5982093987546602893237069845532639262,
  7311484242607643314421126516214693914,5451829354977623763689204380707240149022,7311484242608348275192645201416028190,7976260499776930464488632000127795226,5452494131234793051134419791370506076190,7976260499777635720408055864681955358,8640955627307803007658264514875457562,5453158826362323923972737329064606564382,
  8640955627308508558725593558782443550,9305650754838675550827897029623119898,5453823521489854796811054866758707052574,9305650754839381397043131252882931742,9970345882369548093997529544370782234,5454488216617385669649372404452807540766,9970345882370254235360668946983419934,10635041009900420637167162059118444570,
  5455152911744916542487689942146908028958,11299736137431293180336794573866106906,664614106840852800122333137735843866,5445182484841856268300423037503978700830,664614106840852886429316396395626526,1329309234371725344192737436198076442,5445847179969387848080159233062046138398,1329309234372432666147497556222017566,
  1994004361902597887830801486796914714,5446511875096918720918945202291997802526,1994004361903305504933466786173681694,2658699489433470431432832342330277914,5447176570224449593757695138326883991582,2658699489434178343683402821059870750,3323394616964342974998830002798166042,5447841265351980466596409041166704705566,
  3323394616965051182397305660880584734,3988089744495215518528794468200579098,5448505960479511339435086910811459944478,3988089744495924021075175305635823646,4652784872026088062022725738537517082,5449170655607042212273728747261149708318,4652784872026796859717011755325587486,5982093997449418541932527343949152282,
  5450499964732465543048786454045914169374,5982093997450127634774718540090048542,6646870254618705692288293990339543066,5451164740989634830494290125871657386014,6646870254619415080278390365833265182,7976179380042036172089974020322197530,5452494050115058161269239711080992866334,8640955637211323322121450707216334874,
  5453158826372227448714419092947239829534,9305650764742195865291083221963997210,5453823521499758321552736630641340317726,9970345892273068408460715736711659546,5454488216627289194391054168335440805918,10635041019803940951630348251459321882,664614116744373114405379734975348762,5445182484851759788615246516056502665246]
private def E149 : List Nat := [
  664614116744373201252794948919590942,1329309244275245658511808440463097882,5445847179979291372821696881756603547678,1329309244275957407685146250779426846,1994004371806118202149872491061936154,5446511875106822245660482850986555211806,1994004371806830246471115480731090974,2658699499336990745751903346595299354,
  5447176570234353118499232787021441400862,2658699499337703085221051515617280030,3323394626867863289317901007063187482,5447841265361883991337946689861262114846,3323394626868575923934954355437994014,3988089754398735832847865472465600538,5448505960489414864176624559506017353758,3988089754399448762612824000193232926,
  4652784881929608376341796742802538522,5449170655616945737015266395955707117598,4652784881930321601254660449882996766,5982094007352938856251598348214173722,5450499964742369067790324102740471578654,5982094007353652376312367234647457822,6646870264522226006607364994604564506,5451164740999538355235827774566214795294,
  7311565392053098549957141494447046682,5451829436127069228074325456245410103326,8640874517476429029722792727410737178,5453158745252492558849239012657726619678,9305650774645716179718240617285910554,5453823521509661846294382365726954618910,9970345902176588722887873132033572890,664614126647893428688426332214853658,
  5445182484861663308930069994609026629662,664614126647893516076273501443555358,1329309254178765972830879444728119322,5445847179989194897563234530451160956958,1329309254179482149222794945336836126,1994004381709638516468943495326957594,5446511875116725770402020499681112621086,1994004381710354988008764175288500254,
  2658699509240511060070974350860320794,5447176570244256643240770435715998810142,2658699509241227826758700210174689310,3323394636771383603636972011328208922,5447841265371787516079484338555819524126,3323394636772100665472603049995403294,3988089764302256147166936476730621978,5448505960499318388918162208200574763038,
  3988089764302973504150472694750642206,4652784891833128690660867747067559962,5449170655626849261756804044650264526878,5982094017256459170570669352479195162,5450499964752272592531861751435028987934,5982094017257177117850015929204867102,6646870274425746320926435998869585946,5451164741009441879977365423260772204574,
  7311565401956618864276212498712068122,5451829436136972752815863104939967512606,7976260529487491407589960201535586330,5452494131264503625654324757822143856670,9305569654910821887319582637480312858,5453823440389926956429202285437441409054,9970345912080109037279001730336522266,5454488216647096243874309609709650444318,
  10635041039610981580448634245084184602,664614136551413742971472929454358554,5445182484871566829244893473161550594078,664614136551413830899752053967519774,1329309264082286287149950448993140762,5445847179999098422304772179145718366238,1329309264083006890760443639894245406,1994004391613158830788014499591979034,
  5446511875126629295143558148375670030366,1994004391613879729546412869845909534,2658699519144031374390045355125342234,5447176570254160167982308084410556219422,2658699519144752568296348904732098590,3323394646674903917956043015593230362,5447841265381691040821021987250376933406,3323394646675625407010251744552812574,
  3988089774205776461486007480995643418,5448505960509221913659699856895132172318,3988089774206498245688121389308051486,4652784901736649004979938751332581402,5449170655636752786498341693344821936158,5982094027159979484889740356744216602,5450499964762176117273399400129586397214,5982094027160701859387664623762276382,
  6646870284329266635245507003134607386,5451164741019345404718903071955329613854,7311565411860139178595283502977089562,5451829436146876277557400753634524921886,7976260539391011721909031205800607770,5452494131274407150395862406516701265950,8640955666921884265186750111605162010,5453158826401938023234288030601858646046,
  9970264792345214744880343750530924570,664614146454934057254519526693863450,5445182484881470349559716951714074558494,664614146454934145723230606491484190,1329309273985806601469021453258162202,5445847180009001947046309827840275775518,1994004401516679145107085503857000474,5446511875136532819885095797070227439646,
  1994004401517404471084061564403318814,2658699529047551688709116359390363674,5447176570264063692723845733105113628702,3323394656578424232275114019858251802,5447841265391594565562559635944934342686,3323394656579150148547900439110221854,3988089784109296775805078485260664858,5448505960519125438401237505589689581598,
  4652784911640169319299009755597602842,5449170655646656311239879342039379345438,5982094037064226600925313318319685662,5451164741029248929460440720649887023134,7311565421763659492914354507242111002,664614156358454371537566123933368346,5445182484891373869874540430266598522910,1329309283889326915788092457523183642,
  5445847180018905471787847476534833184798,1994004411420199459426156508122021914,5446511875146436344626633445764784848926,2658699538951072003028187363655385114,5447176570273967217465383381799671037982,3323394666481944546594185024123273242,5447841265401498090304097284639491751966,3988089794012817090124149489525686298]
private def E150 : List Nat := [
  5448505960529028963142775154284246990878,4652784921543689633618080759862624282,664614096938541411658901170207916058,5445182484831953956915202197268157530142,664614096938541501208476160574455838,1329309224469413955693285515525718042,5445847179959485563254971247283128107038,1329309224470147840959511777303986206,
  1994004352000286499331349566124556314,5446511875087016436093757216513079771166,1994004352001020679745481007255650334,2658699479531159042933380421657919514,5447176570214547308932507152547965960222,2658699479531893518495417042141839390,3323394607062031586499378082125807642,5447841265342078181771221055387786674206,
  3323394607062766357209319881962553374,3988089734592904130029342547528220698,5448505960469609054609898925032541913118,3988089734593639195887189526717792286,4652784862123776673523273817865158682,5449170655597139927448540761482231676958,4652784862124512034529025976407556126,5317479989654649216981171893136621594,
  5449835350724670800287146564736855965726,5317479989655384873134829231031844894,7311403112970437633306843833622954010,5451829273847986588998620141856695123998,7311403112971173584608406350871003166,7976260499778139390308277471999524890,5452494131234794291050769480674424520734,7976260499778875636757745168600399902,
  8640955627309011933477909986747187226,5453158826362325163889087018368525008926,8640955627309748475075282862700888094,9305650754839884476647542501494849562,5453823521489856036727404556062625497118,9305650754840621313392820556801376286,9970345882370757019817175016242511898,5454488216617386909565722093756725985310,
  9970345882371494151710358250901864478,10635041009901629562986807530990174234,5455152911744917782404039631450826473502,10635041009902366990027895945002352670,11299736137432502106156440045737836570,664614106842061725941947767447420954,5445182484841857477230025675820681494558,664614106842061816031954713098420254,
  1329309234372934270012356519790739482,5445847179969389087996508895977685516318,1329309234373672582497160471861395486,1994004361903806813650420570389577754,5446511875096919960835294865207637180446,1994004361904545421283129701813059614,2658699489434679357252451425922940954,5447176570224450833674044801242523369502,
  2658699489435418260033065736699248670,3323394616965551900818449086390829082,5447841265351981706512758704082344083486,3323394616966291098746968576519962654,3988089744496424444348413551793242138,5448505960479512579351436573727099322398,3988089744497163937424838221275201566,4652784872027296987842344822130180122,
  5449170655607043452190078410176789086238,4652784872028036776066674670964965406,5317479999558169531300242897401643034,5449835350734574325028684213431413375006,5317479999558909614672477925589254174,6646789124981500011174011307747803162,5451164659859997655803705887021112360990,6646789124982240389694151515288240158,
  7976179380043245097909619492193927194,5452494050115059401185589400384911310878,7976179380043985771577664879087190046,8640955637212532247941096179088064538,5453158826372228688630768782251158274078,8640955637213273216757046745334153246,9305650764743404791110728693835726874,5453823521499759561469086319945258762270,
  9970345892274277334280361208583389210,5454488216627290434307403857639359250462,10635041019805149877449993723331051546,5455152911754821307145721395333459738654,11299736147336022420619626238078713882,664614116745582040224994364686925850,5445182484851760997544849154373205458974,664614116745582130855433265622384670,
  1329309244276454584331427524055760922,5445847179979292612738046544672242925598,1329309244277197324034809166418804766,1994004371807327127969491574654599194,5446511875106823485576832513902194589726,1994004371808070162820778396370468894,2658699499338199671571522430187962394,5447176570234354358415582449937080778782,
  2658699499338943001570714431256657950,3323394626869072215137520090655850522,5447841265361885231254296352776901492766,3323394626869815840284617271077371934,3988089754399944758667484556058263578,5448505960489416104092974222421656731678,3988089754400688678962486915832610846,4652784881930817302161415826395201562,
  5449170655616946976931616058871346495518,4652784881931561517604323365522374686,5317480009461689845619313901666664474,5449835350744477849770221862125970784286,5317480009462434356210126620146663454,6646789134885020325493082312012824602,5451164659869901180545243535715669770270,6646789134885765131231800209845649438,
  7311565392054307475776786966318776346,5451829436127070467990675145549328547870,8640874517477637955542438199282466842,5453158745252493798765588701961645064222,8640874517478383351576966455820943390,9305650774646925105537886089157640218,5453823521509663086210732055030873063454,9970345902177797648707518603905302554,
  5454488216637193959049049592724973551646,10635041029708670191877151118652964890,664614126649102354508040961926430746,5445182484861664517859672632925729423390,664614126649102445678911818146349086,1329309254179974898650498528320782362,5445847179989196137479584193366800334878,1329309254180722065572457860976214046]
private def E151 : List Nat := [
  1994004381710847442288562578919620634,5446511875116727010318370162596751999006,1994004381711594904358427090927878174,2658699509241719985890593434452983834,5447176570244257883157120098631638188062,2658699509242467743108363125814067230,3323394636772592529456591094920871962,5447841265371788755995834001471458902046,
  3323394636773340581822265965634781214,3988089764303465072986555560323285018,5448505960499319628834511871116214140958,3988089764304213420500135610390020126,4652784891834337616480486830660223002,5449170655626850501673153707565903904798,4652784891835086259141972060079783966,5317480019365210159938384905931685914,
  5449835350754381374511759510820528193566,5317480019365959097747775314704072734,6646789144788540639812153316277846042,5451164659879804705286781184410227179550,7311565401957827790095857970583797786,5451829436136973992732212794243885957150,7311565401958577318201058738061836318,7976260529488700333409605673407315994,
  664614136552622668791087559165935642,5445182484871568038174496111478253387806,664614136552622760502390370670313502,1329309264083495212969569532585803802,5445847179999099662221121842061357744158,1329309264084246807110106555533623326,1994004391614367756607633583184642074,5446511875126630535059907811291309408286,
  1994004391615119645896075785485287454,2658699519145240300209664438718005274,5447176570254161407898657747326195597342,2658699519145992484646011820371476510,3323394646676112843775662099185893402,5447841265381692280737371650166016311326,3323394646676865323359914660192190494,3988089774206985387305626564588306458,
  5448505960509223153576049519810771550238,3988089774207738162037784304947429406,4652784901737857930799557834925244442,5449170655636754026414691356260461314078,4652784901738611000679620754637193246,5317480029268730474257455910196707354,5449835350764284899253297159515085602846,5317480029269483839285424009261482014,
  6646789154692060954131224320542867482,5451164659889708230028318833104784588830,7311565411861348104414928974848819226,5451829436146877517473750442938443366430,7976260539392220647728676677672337434,664614146456142983074134156405440538,5445182484881471558489319590030777352222,664614146456143075325868923194277918,
  1329309273987015527288640536850825242,5445847180009003186962659490755915153438,1329309273987771548647755250091032606,1994004401517888070926704587449663514,5446511875136534059801445459985866817566,2658699529048760614528735442983026714,5447176570264064932640195396020753006622,2658699529049517226183660514928885790,
  3323394656579633158094733103450914842,5447841265391595805478909298860573720606,3323394656580390064897563354749599774,3988089784110505701624697568853327898,5448505960519126678317587168505328959518,4652784911641378245118628839190265882,5449170655646657551156229004955018723358,5317480039172250788576526914461728794,
  5317480039173008580823072703818891294,5451164659899611754769856481799341998110,7311565421764868418733999979113840666,664614156359663297357180753644945434,5445182484891375078804143068583301316638,1329309283890535841607711541115846682,5445847180018906711704197139450472562718,1994004411421408385245775591714684954,
  5446511875146437584542983108680424226846,2658699538952280928847806447248048154,5447176570273968457381733044715310415902,3323394666483153472413804107715936282,5447841265401499330220446947555131129886,3988089794014026015943768573118349338,5448505960529030203059124817199886368798,4652784921544898559437699843455287322,
  5449170655656561075897766653649576132638,5317480049075771102895597918726750234,5449835350784091948736372456904200421406,6646789174499101582769366329072910362,664614106843270651761562397158998042,5445182484841858686159087882182099828766,664614106843270745094161074516754462,1329309234374143195831975595330338842,
  5445847179969390323485639981194979442718,1329309234374908071628245689155321886,1994004361905015739470039645929177114,5446511875096921196324425950424931106846,1994004361905780910414214919106986014,2658699489435888283072070501462540314,5447176570224452069163175886459817295902,2658699489436653749164150953993175070,
  3323394616966760826638068161930428442,5447841265351982942001889789299638009886,3323394616967526587878053793813889054,3988089744497633370168032627332841498,5448505960479513814840567658944393248798,3988089744498399426555923438569127966,4652784872028505913661963897669779482,5449170655607044687679209495394083012638,
  4652784872029272265197759888258891806,5317479999559378457119861972941242394,5449835350734575560517815298648707301406,5317479999560145103803563142883180574,5982175127090251000541726853147230234,5450500045862106433356385068708266115102,5982175127091017942373333202441994270,7976098250406039416831365598568087578,
  5452493968985422222067822612633039798302,7976098250406806653810877127215677470,8640955637213741173760737244860219418,5453158826372229924119899889458684755998,8640955637214508705888153952860635166,9305650764744613716930369759607881754,5453823521499760796958217427152785244190,9305650764745381544205691646961123358]
private def E152 : List Nat := [
  9970345892275486260100002274355544090,5454488216627291669796534964846885732382,9970345892276254382523229341061611550,10635041019806358803269634789103206426,5455152911754822542634852502540986220574,10635041019807127220840767035162099742,11299736147337231346439267303850868762,664614116746790966044608994398502938,
  5445182484851762206473911360734623793182,664614116746791059917639627040718878,1329309244277663510151046599595360282,5445847179979293848227177629889536851998,1329309244278432813165894383712731166,1994004371808536053789110650194198554,5446511875106824721065963599119488516126,1994004371809305651951863613664395294,
  2658699499339408597391141505727561754,5447176570234355593904713535154374705182,2658699499340178490701799648550584350,3323394626870281140957139166195449882,5447841265361886466743427437994195419166,3323394626871051329415702488371298334,3988089754401153684487103631597862938,5448505960489417339582105307638950658078,
  3988089754401924168093572133126537246,4652784881932026227981034901934800922,5449170655616948212420747144088640421918,4652784881932797006735408582816301086,5317480009462898771438932977206263834,5449835350744479085259352947343264710686,5317480009463669845341211837440589854,5982175136993771314860797857412251674,
  5450500045872009958097922717402823524382,5982175136994542683910981896999403550,7311484262417101794698533072692936730,5451829354997433288872908357797457035294,7311484262417873458896622291632914462,8640874517478846881362079265054621722,5453158745252495034254719809169171546142,8640874517479618840708073663347425310,
  9305650774648134031357527154929795098,5453823521509664321699863162238399545374,9970345902179006574527159669677457434,5454488216637195194538180699932500033566,10635041029709879117696792184425119770,5455152911764726067376498237626600521758,11299736157240751660866424699172782106,664614126650311280327655591638007834,
  5445182484861665726788734839287147757598,664614126650311374741118179564683294,1329309254181183824470117603860381722,5445847179989197372968715278584094261278,1329309254181957554703543078270140446,1994004381712056368108181654459219994,5446511875116728245807501247814045925406,1994004381712830393489512308221804574,
  2658699509242928911710212509992583194,5447176570244259118646251183848932114462,2658699509243703232239448343107993630,3323394636773801455276210170460471322,5447841265371789991484965086688752828446,3323394636774576070953351182928707614,3988089764304673998806174635862884378,5448505960499320864323642956333508067358,
  3988089764305448909631220827683946526,4652784891835546542300105906199822362,5449170655626851737162284792783197831198,4652784891836321748273057277373710366,5317480019366419085758003981471285274,5449835350754382610000890596037822119966,5317480019367194586878860531997999134,5982175146897291629179868861677273114,
  5450500045881913482839460366097380933662,5982175146898067425448630591556812830,7311484272320622109017604076957958170,5451829355007336813614446006492014444574,7311484272321398200434270986190323742,7976260529489909259229246739179470874,5452494131264506101059805554333588783134,9305569654913239738958869175124197402,
  5453823440389929431834683081948886335518,9970345912082526888918288267980406810,5454488216647098719279790406221095370782,10635041039613399432087920782728069146,5455152911774629592118107943915195858974,11299736167144271975257553297475731482,664614136553831594610702188877512730,5445182484871569247103558317839671722014,
  664614136553831689564596732088647710,1329309264084704138789188608125403162,5445847179999100897710252927278651670558,1329309264085482296241191772827549726,1994004391615576682427252658724241434,5446511875126631770549038896508603334686,1994004391616355135027161002779213854,2658699519146449226029283514257604634,
  5447176570254162643387788832543489523742,2658699519147227973777097037665402910,3323394646677321769595281174725492762,5447841265381693516226502735383310237726,3323394646678100812490999877486116894,3988089774208194313125245640127905818,5448505960509224389065180605028065476638,3988089774208973651168869522241355806,
  4652784901739066856619176910464843802,5449170655636755261903822441477755240478,4652784901739846489810705971931119646,5317480029269939400077074985736306714,5449835350764286134742428244732379529246,5317480029270719328416509226555408414,5982175156800811943498939865942294554,5450500045891817007580998014791938342942,
  5982175156801592166986279286114222110,7311484282224142423336675081222979610,5451829355017240338355983655186571853854,7976260539393429573548317743444492314,5452494131274409625801343203028146192414,7976260539394210387331467522322071582,8640955666924302116826036649249046554,664614146457351908893748786117017626,
  5445182484881472767418381796392195686430,664614146457352004388075284612612126,1329309273988224453108259612390424602,5445847180009004422451790575973209079838,1329309273989007037778840467384959006,1994004401519096996746323662989262874,5446511875136535295290576545203160743966,1994004401519879876564809697336623134]
private def E153 : List Nat := [
  2658699529049969540348354518522626074,5447176570264066168129326481238046933022,2658699529050752715314745732222812190,3323394656580842083914352178990514202,5447841265391597040968040384077867647006,3323394656581625554028648572043526174,3988089784111714627444316644392927258,5448505960519127913806718253722622885918,
  3988089784112498392706518216798765086,4652784911642587170938247914729865242,5449170655646658786645360090172312649758,4652784911643371231348354666488528926,5317480039173459714396145990001328154,5449835350774189659483965893426936938526,5317480039174244069954157921112817694,5982175166704332257818010870207315994,
  664614156360872223176795383356522522,5445182484891376287733205274944719650846,664614156360872319211553837136576542,1329309283891744767427330616655446042,5445847180018907947193328224667766489118,1994004411422617311065394667254284314,5446511875146438820032114193897718153246,2658699538953489854667425522787647514,
  5447176570273969692870864129932604342302,3323394666484362398233423183255535642,5447841265401500565709578032772425056286,3323394666485150295566297266600935454,3988089794015234941763387648657948698,5448505960529031438548255902417180295198,4652784921546107485257318918994886682,5449170655656562311386897738866870059038,
  5317480049076980028715216994266349594,5449835350784093184225503542121494347806,5982175176607852572137081874472337434,664614116747999891864223624110080026,5445182484851763415402433135140757667870,664614116747999988439414033174593566,1329309244278872435970665667081895962,5445847179979295079289090137408485326878,
  1329309244279663875078401902661206046,1994004371809744979608729717680734234,5446511875106825952127876106638436991006,1994004371810536713864371132612870174,2658699499340617523210760573214097434,5447176570234356824966626042673323180062,2658699499341409552614307167499059230,3323394626871490066776758233681985562,
  5447841265361887697805339945513143894046,3323394626872282391328210007319773214,3988089754402362610306722699084398618,5448505960489418570644017815157899132958,3988089754403155230006079652075012126,4652784881933235153800653969421336602,5449170655616949443482659651607588896798,4652784881934028068647916101764775966,
  5317480009464107697258552044692799514,5449835350744480316321265454862213185566,5317480009464900907253719356389064734,5982175136994980240680416924898787354,5450500045872011189159835224921771999262,5982175136995773745823489415947878430,6646870264525852784066248610039300122,5451164740999542061998368961786265337886,
  6646870264526646584357226280441217054,8640793387841641200319854160394682394,5453158664122857850709770472515973546014,8640793387842435295758737010149425182,9305650774649342957177163814602375194,5453823521509665552761775687349534064670,9305650774650137347763951843709943838,9970345902180215500346796329350037530,
  5454488216637196425600093225043634552862,10635041029711088043516428844097699866,5455152911764727298438410762737735041054,11299736157241960586686061358845362202,664614126651520206147270221349584922,5445182484861666935717256613693281632286,664614126651520303262892585698557982,1329309254182392750289736671346917402,
  5445847179989198604030627786103042736158,1329309254183188616616050597218615326,1994004381713265293927800721945755674,5446511875116729476869413755332994400286,1994004381714061455402019827170279454,2658699509244137837529831577479118874,5447176570244260349708163691367880589342,2658699509244934294151955862056468510,
  3323394636775010381095829237947007002,5447841265371791222546877594207701303326,3323394636775807132865858701877182494,3988089764305882924625793703349420058,5448505960499322095385555463852456542238,3988089764306679971543728346632421406,4652784891836755468119724973686358042,5449170655626852968224197300302146306078,
  4652784891837552810185564796322185246,5317480019367628011577623048957820954,5449835350754383841062803103556770594846,5317480019368425648791368050946474014,5982175146898500554999487929163808794,5450500045881914713901372873616329408542,5982175146899298487361138110505287710,6646870274429373098385319614304321562,
  5451164741009445586739906610480822747166,6646870274430171325894874974998626334,7976179399852703578187021634519531546,5452494050134868917514856217680390783006,7976179399853502100844482174566662174,9305569654914448664778505834796777498,5453823440389930662896595607060020854814,9305569654915247482583871554196733982,
  9970345912083735814737924927652986906,5454488216647099950341702931332229890078,10635041039614608357907557442400649242,5455152911774630823180020469026330378270,11299736167145480901077189957148311578,664614136555040520430316818589089818,5445182484871570456032080092245805596702,664614136555040618086371138222522398,
  1329309264085913064608807675611938842,5445847179999102128772165434797600145438,1329309264086713358153699291776024606,1994004391616785608246871726210777114,5446511875126633001610951404027551809566,1994004391617586196939668521727688734,2658699519147658151848902581744140314,5447176570254163874449701340062437998622]
private def E154 : List Nat := [
  2658699519148459035689604556613877790,3323394646678530695414900242212028442,5447841265381694747288415242902258712606,3323394646679331874403507396434591774,3988089774209403238944864707614441498,5448505960509225620127093112547013951518,3988089774210204713081377041189830686,4652784901740275782438795977951379482,
  5449170655636756492965734948996703715358,4652784901741077551723213490879594526,5317480029271148325896694053222842394,5449835350764287365804340752251328004126,5317480029271950390329016745503883294,5982175156802020869318558933428830234,5450500045891818238642910522310886817822,5982175156802823228898786805062696990,
  6646870284332893412704390618569343002,5451164741019349111481444259175380156446,6646870284333696067432523669556035614,7976179409756223892506092638784552986,5452494050144772442256393866374948192286,8640955666925511042645673308921626650,5453158826401941729701681352224438091806,9970264792348841522339266947847389210,
  5454488135527365060476522851042716680222,10635041049518128672262657243684634650,5455152911784534347921594146517906751518,10635041049518932507582411012082630686,11299736177049001215432289758432296986,664614146458560834713363415828594714,5445182484881473976346903570798329561118,664614146458560932909849690746486814,
  1329309273989433378927878679876960282,5445847180009005653513703083492157554718,1329309273990238099691347986333433886,1994004401520305922565942730475798554,5446511875136536526352489052722109218846,1994004401521110938477317216285098014,2658699529051178466167973586009161754,5447176570264067399191238988756995407902,
  2658699529051983777227253251171287070,3323394656582051009733971246477049882,5447841265391598272029952891596816121886,3323394656582856615941156090992001054,3988089784112923553263935711879462938,5448505960519129144868630761241571360798,3988089784113729454619025735747239966,4652784911643796096757866982216400922,
  5449170655646660017707272597691261124638,4652784911644602293260862185437003806,5317480039174668640215765057487863834,5449835350774190890545878400945885413406,5317480039175475131866665440061292574,5982175166705541183637629937693851674,5450500045901721763384448171005444227102,6646870294236413727023461622834364442,
  5451164741029252636222981907869937565726,7976179419659744206825163643049574426,5452494050154675966997931515069505601566,8640955676829031356964744313186648090,5453158826411845254443219000918995501086,9305650804359903900206434421972238362,664614156362081148996410013068099610,5445182484891377496661727049350853525534,
  664614156362081247733328243270451230,1329309283892953693246949684141981722,5445847180018909178255240732186714963998,1329309283893762841228996680890843166,1994004411423826236885013734740819994,5446511875146440051094026701416666628126,2658699538954698780487044590274183194,5447176570273970923932776637451552817182,
  3323394666485571324053042250742071322,5447841265401501796771490540291373531166,3988089794016443867583006716144484378,5448505960529032669610168409936128770078,3988089794017254196156674430304649246,4652784921547316411076937986481422362,5449170655656563542448810246385818533918,4652784921548127034798510879994413086,
  5317480049078188954534836061752885274,5449835350784094415287416049640442822686,5317480049078999873404314134618701854,5982175176609061497956700941958873114,5450500045911625288125985819700001636382,5982175176609872711974084194177515550,6646870304139934041342532627099385882,664614126652729131966884851061162010,
  5445182484861668144645237956144131047454,664614126652729231244235036547973150,1329309254183601676109355730780389402,5445847179989199830665321715923645759518,1329309254184415251309980417821638686,1994004381714474219747419781379227674,5446511875116730703504107685153597423646,1994004381715288090095949647773302814,
  2658699509245346763349450636912590874,5447176570244261576342857621188483612702,2658699509246160928845885682659491870,3323394636776219306915448297380479002,5447841265371792449181571524028304326686,3323394636777033767559788522480205854,3988089764307091850445412762782892058,5448505960499323322020249393673059565598,
  3988089764307906606237658167235444766,4652784891837964393939344033119830042,5449170655626854194858891230122749329438,4652784891838779444879494616925208606,5317480019368836937397242108391292954,5449835350754385067697497033377373618206,5317480019369652283485297871549497374,5982175146899709480819106988597280794,
  5450500045881915940536066803436932431902,5982175146900525122055067931108311070,6646870274430582024204938673737793562,5451164741009446813374600540301425770526,6646870274431397960588804795601649694,7311565401961454567554737163812831258,5451829436136977686213098243970853634078,7311565401962270799086508465029513246,
  9305488525277242983772309519102738458,5453823359260293474924463721505496367134,9305488525278059510451985999672246302,9970345912084944740557557181225992218,5454488216647101176976396874346972446750,9970345912085761562385138841148325918,10635041039615817283727189695973654554,5455152911774632049814714412041072934942]
private def E155 : List Nat := [
  10635041039616634400702676535248814110,11299736167146689826896822210721316890,664614136556249446249931448300666906,5445182484871571664960061434696655011870,664614136556249546067713589071937566,1329309264087121990428426735045410842,5445847179999103355406859364618203168798,1329309264087939992847629112379047966,
  1994004391617994534066490785644249114,5446511875126634228245645333848154832926,1994004391618812831633598342330712094,2658699519148867077668521641177612314,5447176570254165101084395269883041021982,2658699519149685670383534377216901150,3323394646679739621234519301645500442,5447841265381695973923109172722861735966,
  3323394646680558509097437217037615134,3988089774210612164764483767047913498,5448505960509226846761787042367616974878,3988089774211431347775306861792854046,4652784901741484708258415037384851482,5449170655636757719600428878817306738718,4652784901742304186417143311482617886,5317480029272357251716313112656314394,
  5449835350764288592439034682071931027486,5317480029273177025022946566106906654,5982175156803229795138177992862302234,5450500045891819465277604452131489841182,5982175156804049863592716625665720350,6646870284334102338524009678002815002,5451164741019350338116138188995983179806,6646870284334922702126453490159058974,
  7311565411864974881873808168077852698,5451829436146881210954635892665411043358,7311565411865795540624157159586922526,8640874537288305361639476993227587610,5453158745272304541729549466669913604126,8640874537289126315537731164089483294,9970264792350050448158899201420394522,5454488135527366287111216794057459236894,
  9970264792350871697205058551635116062,10635041049519337598082289497257639962,5455152911784535574556288089532649308190,10635041049520159142276354026825187358,11299736177050210141251922012005302298,664614146459769760532978045540171802,5445182484881475185274884913249178976286,664614146459769860891192141595901982,
  1329309273990642304747497739310432282,5445847180009006880148397013312760578078,1329309273991464734385277806936457246,1994004401521514848385561789909270554,5446511875136537752987182982542712242206,1994004401522337573171247036888121374,2658699529052387391987592645442633754,5447176570264068625825932918577598431262,
  2658699529053210411921183071774310430,3323394656583259935553590305910521882,5447841265391599498664646821417419145246,3323394656584083250635085911595024414,3988089784114132479083554771312934938,5448505960519130371503324691062174384158,3988089784114956089312955556350263326,4652784911645005022577486041649872922,
  5449170655646661244341966527511864147998,4652784911645828927954792006040027166,5317480039175877566035384116921335834,5449835350774192117180572330766488436766,5317480039176701766560595260664315934,5982175166706750109457248997127323674,5450500045901722990019142100826047250462,5982175166707574605130365320223129630,
  6646870294237622652843080682267836442,5451164741029253862857675837690540589086,6646870294238447443664102184716468254,7311565421768495196192879172342874138,5451829436156784735696173541359968452638,8640874547191825675958547997492609050,5453158745282208066471087115364471013406,9305650804361112826026066675545243674,
  9305650804361938502290803716052353054,10634959929784443305683631517452042266,664614156363290074816024642779676698,5445182484891378705589708391801702940702,1329309283894162619066568743575453722,5445847180018910404889934662007317987358,1329309283894989475922926501493866526,1994004411425035162704632794174291994,
  5446511875146441277728720631237269651486,2658699538955907706306663649707655194,5447176570273972150567470567272155840542,3323394666486780249872661310175543322,5447841265401503023406184470111976554526,3323394666487607992172734606152433694,3988089794017652793402625775577956378,5448505960529033896244862339756731793438,
  3988089794018480830850604250907672606,4652784921548525336896557045914894362,5449170655656564769083504176206421557278,4652784921549353669492440700597436446,5317480049079397880354455121186357274,5449835350784095641922109979461045846046,5317480049080226508098243955221725214,5982175176610270423776320001392345114,
  5450500045911626514760679749520604659742,5982175176611099346668014014780538910,6646870304141142967162151686532857882,664614136557458372069546078012243994,5445182484871572873887502345192219967518,664614136557458473508624084636893214,1329309264088330916248045786425819162,5445847179999104577614334716740460740638,
  1329309264089162200322981234636619806,1994004391619203459886109837024657434,5446511875126635450453120685970412404766,1994004391620035039108950464588283934,2658699519150076003488140692558020634,5447176570254166323291870622005298593822,2658699519150907877858886499474472990,3323394646680948547054138353025908762,
  5447841265381697196130584524845119307806,3323394646681780716572789339295186974,3988089774211821090584102818428321818,5448505960509228068969262394489874546718,3988089774212653555250658984050425886,4652784901742693634078034088765259802,5449170655636758941807904230939564310558,4652784901743526393892495433740189726]
private def E156 : List Nat := [
  5317480029273566177535932164036722714,5449835350764289814646510034194188599326,5317480029274399232498298688364478494,5982175156804438720957797044242710554,5450500045891820687485079804253747413022,5982175156805272071068068747923292190,6646870284335311264343628729383223322,5451164741019351560323613541118240751646,
  6646870284336144909601805612416630814,7311565411866183807693427219458261018,5451829436146882433162111244787668615198,7311565411867017748099509281844494366,7976260539397056351007192514467823642,5452494131274413306000572915262031003678,7976260539397890586561179756206882846,9970183662712844767188731674692255770,
  5454488054397729094711902359601608261662,9970183662713679297890624095784140830,10635041049520546523901917344731070490,5455152911784536796763763450450999902238,10635041049521381349751714945175781406,11299736177051419067071549859478732826,664614146460978686352592675251748890,5445182484881476394202325823744743931934,
  664614146460978788332102637160857630,1329309273991851230567116790690840602,5445847180009008102355872365435018149918,1329309273992686941860629929194029086,1994004401522723774205180841289678874,5446511875136538975194658334664969814046,1994004401523559780646599159145693214,2658699529053596317807211696823042074,
  5447176570264069848033408270699856003102,2658699529054432619396535194031882270,3323394656584468861373209357290930202,5447841265391600720872122173539676717086,3323394656585305458110438033852596254,3988089784115341404903173822693343258,5448505960519131593710800043184431955998,3988089784116178296788307678607835166,
  4652784911646213948397105093030281242,5449170655646662466549441879634121719838,4652784911647051135430144128297599006,5317480039177086491855003168301744154,5449835350774193339388047682888746008606,5317480039177923974035947382921887774,5982175166707959035276868048507731994,5450500045901724212226617452948304822302,
  5982175166708796812605717442480701470,6646870294238831578662699733648244762,5451164741029255085065151189812798160926,6646870294239669651139454306974040094,7311565421769704122012498223723282458,5451829436156785957903648893482226024478,7976260549300576665326263518732845082,5452494131284316830742110563956588412958,
  9305569674723907145055899148817104922,5453823440409740161516988104766025498654,10634959929785652231503259364925472794,10634959929786491484571634655662571550,11299736186954939381390620863743754266,664614156364499000635639272491253786,5445182484891379914517149302297267896350,1329309283895371544886187794955862042,
  5445847180018911627097410014129575559198,1329309283896211683398278623751438366,1994004411426244088524251845554700314,5446511875146442499936195983359527223326,1994004411427084522184247853703102494,2658699538957116632126282701088063514,5447176570273973372774945919394413412382,2658699538957957360934183888589291550,
  3323394666487989175692280361555951642,5447841265401504245613659822234234126366,3323394666488830199648086728410005534,3988089794018861719222244826958364698,5448505960529035118452337691878989365278,3988089794019703038325956373165244446,4652784921549734262716176097295302682,5449170655656565991290979528328679129118,
  4652784921550575876967792822855008286,5317480049080606806174074172566765594,5449835350784096864129585331583303417886,5317480049081448715573596077479297054,5982175176611479349595939052772753434,5450500045911627736968155101642862231582,5982175176612321554143366137038110750,6646870304142351892981770737913266202,
  5451164741039158609806688838507355570206,7311565431673224436331569227988303898,5451829436166689482645186542176783433758,7976260559204096979645334522997866522,664614146462187612172207304963325978,5445182484881477603129226302285024428062,664614146462187715232581177441353758,1329309273993060156386735834018185242,
  5445847180009009320136129139858930270238,1329309273993904722117404353106149406,1994004401523932700024799884617023514,5446511875136540192974915109088881934366,1994004401524777560903373583057813534,2658699529054805243626830740150386714,5447176570264071065813665045123768123422,2658699529055650399653309617944002590,
  3323394656585677787192828400618274842,5447841265391601938652378947963588837406,3323394656586523238367212457764716574,3988089784116550330722792866020687898,5448505960519132811491056817608344076318,3988089784117396077045082102519955486,4652784911647422874216724136357625882,5449170655646663684329698654058033840158,
  4652784911648268915686918552209719326,5317480039178295417674622211629088794,5449835350774194557168304457312658128926,5317480039179141754292721806834008094,5982175166709167961096487091835076634,5450500045901725430006874227372216942622,5982175166710014592862491866392821790,6646870294240040504482318776975589402,
  5451164741029256302845407964236710281246,6646870294240887431396228730886160414,7311565421770913047832117267050627098,5451829436156787175683905667906138144798,7311565421771760269893932400314023966,7976260549301785591145882562060189722,5452494131284318048522367338380500533278,7976260549302633108355602874676412446]
private def E157 : List Nat := [
  8640955676832658134423614662004277274,5453158826411848921360792975659797446686,8640955676833505946781240153973325854,10634878800148446550569120627163234330,5455152749535164710072086386804309229598,10634878800149294658074651298485108766,11299736186956148307210244305117610010,664614156365707926455253902202830874,
  5445182484891381123444049780837548392478,664614156365708030056059729965318174,1329309283896580470705806838283206682,5445847180018912844877666788553487679518,1329309283897429463655053047663558686,1994004411427453014343870888882044954,5446511875146443717716452757783439343646,1994004411428302302441022277615222814,
  2658699538958325557945901744415408154,5447176570273974590555202693818325532702,2658699538959175141190958312501411870,3323394666489198101511899404883296282,5447841265401505463393916596658146246686,3323394666490047979904861152322125854,3988089794020070645041863870285709338,5448505960529036336232594466302901485598,
  3988089794020920818582730797077364766,4652784921550943188535795140622647322,5449170655656567209071236302752591249438,4652784921551793657224567246767128606,5317480049081815731993693215894110234,5449835350784098081909842106007215538206,5317480049082666495830370501391417374,5982175176612688275415558096100098074,
  5450500045911628954748411876066774351902,5982175176613539334400140560950231070,6646870304143560818801389781240610842,5451164741039159827586945612931267690526,6646870304144412172933877425443569694,7311565431674433362151188271315648538,5451829436166690700425443316600695554078,7311565431675285011431581094871433246,
  7976260559205305905464953566325211162,5452494131294221573263904987075057942558,8640955686736178448742685666269298714,5453158826421752446102330624354354855966,9970264812159508928436288101288083482,664614156366916852274868531914407962,5445182484891382332370409827422544429086,664614156366916956416106314961354782,
  1329309283897789396525425873557487642,5445847180018914058230704985279054348318,1329309283898642816693249773230227486,1994004411428661940163489924156325914,5446511875146444931069490954509006012446,1994004411429515655479219003181891614,2658699538959534483765520779689689114,5447176570273975803908240890543892201502,
  2658699538960388494229155038068080670,3323394666490407027331518440157577242,5447841265401506676746954793383712915486,3323394666491261332943057877888794654,3988089794021279570861482905559990298,5448505960529037549585632663028468154398,3988089794022134171620927522644033566,4652784921552152114355414175896928282,
  5449170655656568422424274499478157918238,4652784921553007010262763972333797406,5317480049083024657813312251168391194,5449835350784099295262880302732782207006,5317480049083879848868567226958086174,5982175176613897201235177131374379034,5450500045911630168101450072792341020702,5982175176614752687438337286516899870,
  6646870304144769744621008816514891802,5451164741039161040939983809656834359326,6646870304145625525972074151010238494,7311565431675642287970807306589929498,5451829436166691913778481513326262222878,7311565431676498364469777820438102046,7976260559206514831284572601599492122,5452494131294222786616943183800624611358,
  7976260559207371202931448294800490526,8640955686737387374562304701543579674,5453158826421753659455368821079921524766,8640955686738244041357085574097403934,9305650814268259917804003606422192154,5453823521549284532293758425164152963102,11299573937584048333913476376515674138,58872484741513,
  67925734600965,72323781112069,72461220065541,72491284836613,72491419054341,72491423248645,72491423379717,72491423383813,
  72491423383941,40712821813509,45110868324613,45248307278085,45252602245381,45252736463109,45252740657413,45252740788485,
  45252740792581,45252740792709,45252740792713,67952335688705,72350382199809,72487821153281,72492116120577,72492250338305,
  72492254532609,72492254658817,72492254662913,72492254663681,72492254662945,63412416709505,58872497763201,63270544274305,
  63407983227777,63412278195073,63412412412801,63412416607105,63412416738177,63412416738305,63412416710557,63412416708737]
private def E158 : List Nat := [
  63412416708865,63412416708869,63412416708993,63412416708997,63412416709001,53907498885381,53907633103109,49385179341061,
  49805569855749,49805574050053,49805578244357,67952335687809,67952335687937,67952335687941,71499147391237,36172902835461,
  36172902708741,31632985167113,36172899816713,36172903749133,36172904019209,31633006146825,72492254667905,67668590751873,
  67668590752001,67668590752005,63690896847109,72066637262977,72066637263105,72066637263109,63828335800581,72478954123393,
  72478954123521,67951504404741,54332579959681,54332579963777,68226382311685,68230677278981,37139409023237,37276847976709,
  67930029568261,37414286930181,72328076079365,72465515032837,36172904280325,36172904411397,67930168115461,36172904542469,
  72328214626565,72465653580037,58871943540997,63269990052101,63407429005573,63411723972869,63412395061509,63412399255813,
  63412399386885,63412399390981,63412399391109,63412399391113,36172902835845,36172902835973,63394682651017,36172902836101,
  67792729162121,67930168115593,67952314040581,67952314040709,67952314040713,40712823390469,40712823390597,40712823390601,
  72492254666881,72492254667009,72492254667013,72492254667137,72492254667141,72492254667145,66718987202821,67818498830597,
  67819191702529,71358352994565,31681579331845,72349689327877,71358621430021,72487128281349,67811138638849,72316403331333,
  72456787734789,72456787865861,72487799505157,72456787996933,72492094472453,72492228690181,36207401120005,36211696087301,
  67930163785989,67916867597829,67930843398537,36215991054597,72328210297093,72314914108933,36174115123461,36174249341189,
  67930167980293,36174383558917,72328214491397,72465653444869,71357274924165,71357274924293,71782753780105,71357274924421,
  71920192733577,71924487700873,72456786552325,72456786552453,72487799505289,72456786552581,72492094472585,72492228690313,
  71357274924549,71357274924677,72207955542409,71357274924805,72345394495881,72349689463177,67810463220609,67947902174081]
private def E159 : List Nat := [
  72208509731713,72345948685185,72483387638657,72220701896965,72221394633601,72358140850437,72358833587073,66817356006533,
  72456786552069,68209743643017,72456786552197,68209877860745,72478941135241,63412416582529,67213311230345,67243376001417,
  71748662477193,71778727248265,72456786551813,71215402513541,72470082765193,66817356006661,68213770174857,59151809151873,
  59289248105345,67952197141377,59426687058817,72350243652481,72487682605953,58872518837121,58872523031425,67952335684481,
  58872527225729,72350382195585,72487821149057,58872497729665,58872497729793,58872497729797,58872497729921,58872497729925,
  58872497729929,63412416688137,63412416688265,63412416692233,63412416692361,63412416692237,63412416692365,63412416692617,
  72465653575817,72465653579913,72465653579917,59151116415237,59288555368709,72207816995077,72345255948549,72349550915845,
  72482694902021,72486989869317,58885521179521,58889816146817,67952331359105,58894111114113,72350377870209,72487816823681,
  67951642951941,67951642952069,67951642952073,63828474347781,63828474347909,63828474347913,68226520858885,68226520859013,
  68226520859017,68230815826181,58872497713161,58872497713289,58872497717257,58872497717385,58872497717261,58872497717389,
  58872497717641,72491423379593,72491423383689,72491423383693]
private def entries (v : Nat) : List Entry :=
  ((if v < 80 then (if v < 40 then (if v < 20 then (if v < 10 then (if v < 5 then (if v < 2 then (if v < 1 then E0 else E1) else (if v < 3 then E2 else (if v < 4 then E3 else E4))) else (if v < 7 then (if v < 6 then E5 else E6) else (if v < 8 then E7 else (if v < 9 then E8 else E9)))) else (if v < 15 then (if v < 12 then (if v < 11 then E10 else E11) else (if v < 13 then E12 else (if v < 14 then E13 else E14))) else (if v < 17 then (if v < 16 then E15 else E16) else (if v < 18 then E17 else (if v < 19 then E18 else E19))))) else (if v < 30 then (if v < 25 then (if v < 22 then (if v < 21 then E20 else E21) else (if v < 23 then E22 else (if v < 24 then E23 else E24))) else (if v < 27 then (if v < 26 then E25 else E26) else (if v < 28 then E27 else (if v < 29 then E28 else E29)))) else (if v < 35 then (if v < 32 then (if v < 31 then E30 else E31) else (if v < 33 then E32 else (if v < 34 then E33 else E34))) else (if v < 37 then (if v < 36 then E35 else E36) else (if v < 38 then E37 else (if v < 39 then E38 else E39)))))) else (if v < 60 then (if v < 50 then (if v < 45 then (if v < 42 then (if v < 41 then E40 else E41) else (if v < 43 then E42 else (if v < 44 then E43 else E44))) else (if v < 47 then (if v < 46 then E45 else E46) else (if v < 48 then E47 else (if v < 49 then E48 else E49)))) else (if v < 55 then (if v < 52 then (if v < 51 then E50 else E51) else (if v < 53 then E52 else (if v < 54 then E53 else E54))) else (if v < 57 then (if v < 56 then E55 else E56) else (if v < 58 then E57 else (if v < 59 then E58 else E59))))) else (if v < 70 then (if v < 65 then (if v < 62 then (if v < 61 then E60 else E61) else (if v < 63 then E62 else (if v < 64 then E63 else E64))) else (if v < 67 then (if v < 66 then E65 else E66) else (if v < 68 then E67 else (if v < 69 then E68 else E69)))) else (if v < 75 then (if v < 72 then (if v < 71 then E70 else E71) else (if v < 73 then E72 else (if v < 74 then E73 else E74))) else (if v < 77 then (if v < 76 then E75 else E76) else (if v < 78 then E77 else (if v < 79 then E78 else E79))))))) else (if v < 120 then (if v < 100 then (if v < 90 then (if v < 85 then (if v < 82 then (if v < 81 then E80 else E81) else (if v < 83 then E82 else (if v < 84 then E83 else E84))) else (if v < 87 then (if v < 86 then E85 else E86) else (if v < 88 then E87 else (if v < 89 then E88 else E89)))) else (if v < 95 then (if v < 92 then (if v < 91 then E90 else E91) else (if v < 93 then E92 else (if v < 94 then E93 else E94))) else (if v < 97 then (if v < 96 then E95 else E96) else (if v < 98 then E97 else (if v < 99 then E98 else E99))))) else (if v < 110 then (if v < 105 then (if v < 102 then (if v < 101 then E100 else E101) else (if v < 103 then E102 else (if v < 104 then E103 else E104))) else (if v < 107 then (if v < 106 then E105 else E106) else (if v < 108 then E107 else (if v < 109 then E108 else E109)))) else (if v < 115 then (if v < 112 then (if v < 111 then E110 else E111) else (if v < 113 then E112 else (if v < 114 then E113 else E114))) else (if v < 117 then (if v < 116 then E115 else E116) else (if v < 118 then E117 else (if v < 119 then E118 else E119)))))) else (if v < 140 then (if v < 130 then (if v < 125 then (if v < 122 then (if v < 121 then E120 else E121) else (if v < 123 then E122 else (if v < 124 then E123 else E124))) else (if v < 127 then (if v < 126 then E125 else E126) else (if v < 128 then E127 else (if v < 129 then E128 else E129)))) else (if v < 135 then (if v < 132 then (if v < 131 then E130 else E131) else (if v < 133 then E132 else (if v < 134 then E133 else E134))) else (if v < 137 then (if v < 136 then E135 else E136) else (if v < 138 then E137 else (if v < 139 then E138 else E139))))) else (if v < 150 then (if v < 145 then (if v < 142 then (if v < 141 then E140 else E141) else (if v < 143 then E142 else (if v < 144 then E143 else E144))) else (if v < 147 then (if v < 146 then E145 else E146) else (if v < 148 then E147 else (if v < 149 then E148 else E149)))) else (if v < 155 then (if v < 152 then (if v < 151 then E150 else E151) else (if v < 153 then E152 else (if v < 154 then E153 else E154))) else (if v < 157 then (if v < 156 then E155 else E156) else (if v < 158 then E157 else (if v < 159 then E158 else E159))))))))).map unpack

def chunk (n : Nat) : List (CNF.Clause Nat) := (entries n).map Entry.row

theorem chunk_valid (n : Nat) : ∀ cl ∈ chunk n, Base (cl.relabel decode) := by
  intro cl h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact e.valid

def F : CNF Nat := ⟨((List.range 160).flatMap chunk).toArray⟩

theorem chunk_iff (a : Nat → Bool) (h : F.eval a = true) (n : Nat) (hn : n < 160) :
    ∀ cl ∈ chunk n, cl.eval a = true := by
  intro cl hc
  have mem : cl ∈ F.clauses :=
    List.mem_toArray.mpr (List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,hc⟩)
  rw [CNF.eval,Array.all_eq_true] at h
  obtain ⟨i,hi,e⟩ := Array.mem_iff_getElem.mp mem
  rw [← e]
  exact h i hi

theorem numeric_suffices (unsat : F.Unsat) : RamseyCycle 5 17 := by
  apply suffice_unsat F decode _ unsat
  intro cl hc
  obtain ⟨n,_,h⟩ := List.mem_flatMap.mp (List.mem_toArray.mp hc)
  exact chunk_valid n _ h

#print axioms chunk_valid
#print axioms chunk_iff
#print axioms numeric_suffices
end Erdos556.FiveDense

