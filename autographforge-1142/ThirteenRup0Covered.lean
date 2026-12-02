import ThirteenRup0FinalClose
import ThirteenRup0BindBlock0
import ThirteenRup0BindBlock8
import ThirteenRup0BindBlock16
import ThirteenRup0BindBlock24
import ThirteenRup0BindBlock32
import ThirteenRup0BindBlock40
import ThirteenRup0BindBlock48
import ThirteenRup0BindBlock56
import ThirteenRup0BindBlock64
import ThirteenRup0BindBlock72
import ThirteenRup0BindBlock80
import ThirteenRup0BindBlock88
import ThirteenRup0BindBlock96
import ThirteenRup0BindBlock104
import ThirteenRup0BindBlock112
import ThirteenRup0BindBlock120
import ThirteenRup0BindBlock128
import ThirteenRup0BindBlock136
import ThirteenRup0BindBlock144
import ThirteenRup0BindBlock152
import ThirteenRup0BindBlock160
import ThirteenRup0BindBlock168
import ThirteenRup0BindBlock176
import ThirteenRup0BindBlock184
import ThirteenRup0BindBlock192
import ThirteenRup0BindBlock200
import ThirteenRup0BindBlock208
import ThirteenRup0BindBlock216
import ThirteenRup0BindBlock224

namespace CubicAttachment.ThirteenPort.Normalize.R0
open SimpleGraph Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem rowIso (H : SimpleGraph V) [DecidableRel H.Adj] (F : Fixed H 0)
    (po : PortAnchored H) (i : ℕ) (hi : i<3631) (f : List Bool)
    (e : origin i=.excluded f) (eq : flags H=f) :
    ∃ k : Fin 163, Nonempty (H ≃g catalog k) := by
  have B (b : Fin 227) (r : Fin 16) (h : b.val*16+r.val<3631)
      (E : origin (b.val*16+r.val)=.excluded f) : ∃ k : Fin 163, Nonempty (H ≃g catalog k) := by
    fin_cases b
    · have R := binding0 r
      rw [E] at R
      let row := rows0[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding1 r
      rw [E] at R
      let row := rows1[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding2 r
      rw [E] at R
      let row := rows2[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding3 r
      rw [E] at R
      let row := rows3[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding4 r
      rw [E] at R
      let row := rows4[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding5 r
      rw [E] at R
      let row := rows5[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding6 r
      rw [E] at R
      let row := rows6[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding7 r
      rw [E] at R
      let row := rows7[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding8 r
      rw [E] at R
      let row := rows8[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding9 r
      rw [E] at R
      let row := rows9[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding10 r
      rw [E] at R
      let row := rows10[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding11 r
      rw [E] at R
      let row := rows11[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding12 r
      rw [E] at R
      let row := rows12[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding13 r
      rw [E] at R
      let row := rows13[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding14 r
      rw [E] at R
      let row := rows14[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding15 r
      rw [E] at R
      let row := rows15[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding16 r
      rw [E] at R
      let row := rows16[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding17 r
      rw [E] at R
      let row := rows17[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding18 r
      rw [E] at R
      let row := rows18[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding19 r
      rw [E] at R
      let row := rows19[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding20 r
      rw [E] at R
      let row := rows20[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding21 r
      rw [E] at R
      let row := rows21[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding22 r
      rw [E] at R
      let row := rows22[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding23 r
      rw [E] at R
      let row := rows23[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding24 r
      rw [E] at R
      let row := rows24[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding25 r
      rw [E] at R
      let row := rows25[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding26 r
      rw [E] at R
      let row := rows26[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding27 r
      rw [E] at R
      let row := rows27[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding28 r
      rw [E] at R
      let row := rows28[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding29 r
      rw [E] at R
      let row := rows29[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding30 r
      rw [E] at R
      let row := rows30[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding31 r
      rw [E] at R
      let row := rows31[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding32 r
      rw [E] at R
      let row := rows32[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding33 r
      rw [E] at R
      let row := rows33[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding34 r
      rw [E] at R
      let row := rows34[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding35 r
      rw [E] at R
      let row := rows35[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding36 r
      rw [E] at R
      let row := rows36[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding37 r
      rw [E] at R
      let row := rows37[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding38 r
      rw [E] at R
      let row := rows38[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding39 r
      rw [E] at R
      let row := rows39[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding40 r
      rw [E] at R
      let row := rows40[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding41 r
      rw [E] at R
      let row := rows41[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding42 r
      rw [E] at R
      let row := rows42[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding43 r
      rw [E] at R
      let row := rows43[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding44 r
      rw [E] at R
      let row := rows44[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding45 r
      rw [E] at R
      let row := rows45[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding46 r
      rw [E] at R
      let row := rows46[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding47 r
      rw [E] at R
      let row := rows47[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding48 r
      rw [E] at R
      let row := rows48[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding49 r
      rw [E] at R
      let row := rows49[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding50 r
      rw [E] at R
      let row := rows50[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding51 r
      rw [E] at R
      let row := rows51[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding52 r
      rw [E] at R
      let row := rows52[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding53 r
      rw [E] at R
      let row := rows53[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding54 r
      rw [E] at R
      let row := rows54[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding55 r
      rw [E] at R
      let row := rows55[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding56 r
      rw [E] at R
      let row := rows56[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding57 r
      rw [E] at R
      let row := rows57[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding58 r
      rw [E] at R
      let row := rows58[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding59 r
      rw [E] at R
      let row := rows59[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding60 r
      rw [E] at R
      let row := rows60[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding61 r
      rw [E] at R
      let row := rows61[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding62 r
      rw [E] at R
      let row := rows62[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding63 r
      rw [E] at R
      let row := rows63[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding64 r
      rw [E] at R
      let row := rows64[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding65 r
      rw [E] at R
      let row := rows65[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding66 r
      rw [E] at R
      let row := rows66[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding67 r
      rw [E] at R
      let row := rows67[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding68 r
      rw [E] at R
      let row := rows68[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding69 r
      rw [E] at R
      let row := rows69[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding70 r
      rw [E] at R
      let row := rows70[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding71 r
      rw [E] at R
      let row := rows71[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding72 r
      rw [E] at R
      let row := rows72[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding73 r
      rw [E] at R
      let row := rows73[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding74 r
      rw [E] at R
      let row := rows74[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding75 r
      rw [E] at R
      let row := rows75[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding76 r
      rw [E] at R
      let row := rows76[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding77 r
      rw [E] at R
      let row := rows77[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding78 r
      rw [E] at R
      let row := rows78[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding79 r
      rw [E] at R
      let row := rows79[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding80 r
      rw [E] at R
      let row := rows80[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding81 r
      rw [E] at R
      let row := rows81[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding82 r
      rw [E] at R
      let row := rows82[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding83 r
      rw [E] at R
      let row := rows83[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding84 r
      rw [E] at R
      let row := rows84[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding85 r
      rw [E] at R
      let row := rows85[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding86 r
      rw [E] at R
      let row := rows86[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding87 r
      rw [E] at R
      let row := rows87[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding88 r
      rw [E] at R
      let row := rows88[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding89 r
      rw [E] at R
      let row := rows89[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding90 r
      rw [E] at R
      let row := rows90[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding91 r
      rw [E] at R
      let row := rows91[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding92 r
      rw [E] at R
      let row := rows92[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding93 r
      rw [E] at R
      let row := rows93[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding94 r
      rw [E] at R
      let row := rows94[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding95 r
      rw [E] at R
      let row := rows95[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding96 r
      rw [E] at R
      let row := rows96[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding97 r
      rw [E] at R
      let row := rows97[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding98 r
      rw [E] at R
      let row := rows98[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding99 r
      rw [E] at R
      let row := rows99[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding100 r
      rw [E] at R
      let row := rows100[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding101 r
      rw [E] at R
      let row := rows101[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding102 r
      rw [E] at R
      let row := rows102[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding103 r
      rw [E] at R
      let row := rows103[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding104 r
      rw [E] at R
      let row := rows104[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding105 r
      rw [E] at R
      let row := rows105[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding106 r
      rw [E] at R
      let row := rows106[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding107 r
      rw [E] at R
      let row := rows107[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding108 r
      rw [E] at R
      let row := rows108[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding109 r
      rw [E] at R
      let row := rows109[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding110 r
      rw [E] at R
      let row := rows110[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding111 r
      rw [E] at R
      let row := rows111[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding112 r
      rw [E] at R
      let row := rows112[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding113 r
      rw [E] at R
      let row := rows113[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding114 r
      rw [E] at R
      let row := rows114[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding115 r
      rw [E] at R
      let row := rows115[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding116 r
      rw [E] at R
      let row := rows116[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding117 r
      rw [E] at R
      let row := rows117[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding118 r
      rw [E] at R
      let row := rows118[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding119 r
      rw [E] at R
      let row := rows119[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding120 r
      rw [E] at R
      let row := rows120[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding121 r
      rw [E] at R
      let row := rows121[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding122 r
      rw [E] at R
      let row := rows122[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding123 r
      rw [E] at R
      let row := rows123[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding124 r
      rw [E] at R
      let row := rows124[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding125 r
      rw [E] at R
      let row := rows125[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding126 r
      rw [E] at R
      let row := rows126[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding127 r
      rw [E] at R
      let row := rows127[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding128 r
      rw [E] at R
      let row := rows128[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding129 r
      rw [E] at R
      let row := rows129[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding130 r
      rw [E] at R
      let row := rows130[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding131 r
      rw [E] at R
      let row := rows131[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding132 r
      rw [E] at R
      let row := rows132[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding133 r
      rw [E] at R
      let row := rows133[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding134 r
      rw [E] at R
      let row := rows134[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding135 r
      rw [E] at R
      let row := rows135[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding136 r
      rw [E] at R
      let row := rows136[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding137 r
      rw [E] at R
      let row := rows137[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding138 r
      rw [E] at R
      let row := rows138[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding139 r
      rw [E] at R
      let row := rows139[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding140 r
      rw [E] at R
      let row := rows140[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding141 r
      rw [E] at R
      let row := rows141[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding142 r
      rw [E] at R
      let row := rows142[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding143 r
      rw [E] at R
      let row := rows143[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding144 r
      rw [E] at R
      let row := rows144[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding145 r
      rw [E] at R
      let row := rows145[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding146 r
      rw [E] at R
      let row := rows146[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding147 r
      rw [E] at R
      let row := rows147[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding148 r
      rw [E] at R
      let row := rows148[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding149 r
      rw [E] at R
      let row := rows149[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding150 r
      rw [E] at R
      let row := rows150[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding151 r
      rw [E] at R
      let row := rows151[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding152 r
      rw [E] at R
      let row := rows152[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding153 r
      rw [E] at R
      let row := rows153[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding154 r
      rw [E] at R
      let row := rows154[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding155 r
      rw [E] at R
      let row := rows155[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding156 r
      rw [E] at R
      let row := rows156[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding157 r
      rw [E] at R
      let row := rows157[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding158 r
      rw [E] at R
      let row := rows158[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding159 r
      rw [E] at R
      let row := rows159[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding160 r
      rw [E] at R
      let row := rows160[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding161 r
      rw [E] at R
      let row := rows161[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding162 r
      rw [E] at R
      let row := rows162[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding163 r
      rw [E] at R
      let row := rows163[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding164 r
      rw [E] at R
      let row := rows164[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding165 r
      rw [E] at R
      let row := rows165[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding166 r
      rw [E] at R
      let row := rows166[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding167 r
      rw [E] at R
      let row := rows167[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding168 r
      rw [E] at R
      let row := rows168[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding169 r
      rw [E] at R
      let row := rows169[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding170 r
      rw [E] at R
      let row := rows170[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding171 r
      rw [E] at R
      let row := rows171[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding172 r
      rw [E] at R
      let row := rows172[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding173 r
      rw [E] at R
      let row := rows173[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding174 r
      rw [E] at R
      let row := rows174[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding175 r
      rw [E] at R
      let row := rows175[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding176 r
      rw [E] at R
      let row := rows176[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding177 r
      rw [E] at R
      let row := rows177[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding178 r
      rw [E] at R
      let row := rows178[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding179 r
      rw [E] at R
      let row := rows179[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding180 r
      rw [E] at R
      let row := rows180[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding181 r
      rw [E] at R
      let row := rows181[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding182 r
      rw [E] at R
      let row := rows182[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding183 r
      rw [E] at R
      let row := rows183[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding184 r
      rw [E] at R
      let row := rows184[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding185 r
      rw [E] at R
      let row := rows185[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding186 r
      rw [E] at R
      let row := rows186[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding187 r
      rw [E] at R
      let row := rows187[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding188 r
      rw [E] at R
      let row := rows188[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding189 r
      rw [E] at R
      let row := rows189[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding190 r
      rw [E] at R
      let row := rows190[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding191 r
      rw [E] at R
      let row := rows191[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding192 r
      rw [E] at R
      let row := rows192[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding193 r
      rw [E] at R
      let row := rows193[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding194 r
      rw [E] at R
      let row := rows194[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding195 r
      rw [E] at R
      let row := rows195[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding196 r
      rw [E] at R
      let row := rows196[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding197 r
      rw [E] at R
      let row := rows197[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding198 r
      rw [E] at R
      let row := rows198[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding199 r
      rw [E] at R
      let row := rows199[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding200 r
      rw [E] at R
      let row := rows200[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding201 r
      rw [E] at R
      let row := rows201[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding202 r
      rw [E] at R
      let row := rows202[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding203 r
      rw [E] at R
      let row := rows203[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding204 r
      rw [E] at R
      let row := rows204[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding205 r
      rw [E] at R
      let row := rows205[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding206 r
      rw [E] at R
      let row := rows206[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding207 r
      rw [E] at R
      let row := rows207[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding208 r
      rw [E] at R
      let row := rows208[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding209 r
      rw [E] at R
      let row := rows209[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding210 r
      rw [E] at R
      let row := rows210[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding211 r
      rw [E] at R
      let row := rows211[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding212 r
      rw [E] at R
      let row := rows212[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding213 r
      rw [E] at R
      let row := rows213[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding214 r
      rw [E] at R
      let row := rows214[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding215 r
      rw [E] at R
      let row := rows215[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding216 r
      rw [E] at R
      let row := rows216[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding217 r
      rw [E] at R
      let row := rows217[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding218 r
      rw [E] at R
      let row := rows218[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding219 r
      rw [E] at R
      let row := rows219[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding220 r
      rw [E] at R
      let row := rows220[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding221 r
      rw [E] at R
      let row := rows221[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding222 r
      rw [E] at R
      let row := rows222[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding223 r
      rw [E] at R
      let row := rows223[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding224 r
      rw [E] at R
      let row := rows224[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding225 r
      rw [E] at R
      let row := rows225[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩
    · have R := binding226 (⟨r.val,by change 3616+r.val<3631 at h; omega⟩ : Fin 15)
      rw [E] at R
      let row := rows226[r.val]!
      exact ⟨row.2,Binding.iso_of_flags row.1 H (catalog row.2) F po eq R⟩

  let b : Fin 227 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  exact B b r (E.symm ▸ hi) (E.symm ▸ e)

theorem covered (H : SimpleGraph V) [DecidableRel H.Adj]
    (fx : Fixed H 0) (po : PortAnchored H) (dg : DegreeAnchored H)
    (tri : TriFree H) (so : SortedKeys H 0) :
    ∃ k : Fin 163,Nonempty (H ≃g catalog k) := by
  by_contra no
  apply contradiction_close (assignment H)
  intro i hi valid
  apply origin_satisfied H 0 fx po dg tri so _ valid
  intro f e eq
  exact no (rowIso H fx po i hi f e eq)

#print axioms covered

end CubicAttachment.ThirteenPort.Normalize.R0
