import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3131M : Machine 4 := unpackMachine4 23048996677
noncomputable def c3131tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x328100011ce735dd8015b600000281000115e735dd80001102f35dd8000a95e735dd8000a9ce735dd800005000076a4000005d57589400000cd575894000050000048c00000000001802b6c50000018000000cd57518000005cd57548c000ad00175dd8
noncomputable def c3131tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x502eababa000a900000382000ad00000b1e000005e6bb74500236ce735e2d0000502ebb73500000ce6bb745002365e735e2d0023602f35e2d015365e735e2d0023600175e2d015b60000391500005ce6bb7250153602f35e2d01536ce735e2d
noncomputable def c3131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2867475073) c3131tll c3131tlr
noncomputable def c3131trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x236ce739af2002365e739af201536ce739af20023602f39af20023600179af20153602f39af2015365e739af2000a9ce6abb56000a95e6abb56000115e6abb56015b60000baca00000ce6ababa00005ce6ababa0001102eabb5600011ce6abb56
noncomputable def c3131trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xaece7355ef000ae5e7355ef0000ece7355ef0000e02f355ef046dcce739cd7000ae001755ef0000e5e7355ef046dc5e739cd7046dc02f39cd72a6dc5e739cd7046dc00179cd7046dc0000bcd72a6dc00179cd72a6dc02f39cd72a6dcce739cd7
noncomputable def c3131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 763963012810127) c3131trl c3131trr
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1584052922) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xce7395e73902f3900179ce7355e73502f35cd57500175ce6ab5e6ab02eab0000b00000), (unpackWindows 8 4 5 0x236015b60153600011000ad000a90000500000), c3131t⟩
theorem c3131tll_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131tll.values = true := by
  decide +kernel
theorem c3131tlr_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131tlr.values = true := by
  decide +kernel
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2867475073) c3131tll c3131tlr (by decide +kernel) c3131tll_closed c3131tlr_closed
theorem c3131trl_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131trl.values = true := by
  decide +kernel
theorem c3131trr_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131trr.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 763963012810127) c3131trl c3131trr (by decide +kernel) c3131trl_closed c3131trr_closed
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 3) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1584052922) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 73036677
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c337c323fc7ff10337c0e
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 137036677
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc0ec337c320c0f0f1c0c40f133f003030c0c3cf3f00cd
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 393036677
noncomputable def c3134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfccf0f030fccc3f3303c000c330300c0f03c3c
noncomputable def c3134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3033ccc8f00e3cc3bc0cdf00c400f1f03c4f032
noncomputable def c3134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c3134tl c3134tr
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3134t⟩
theorem c3134tl_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134tl.values = true := by
  decide +kernel
theorem c3134tr_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134tr.values = true := by
  decide +kernel
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c3134tl c3134tr (by decide +kernel) c3134tl_closed c3134tr_closed
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 521036677
noncomputable def c3135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x134c80739b82b3239ce6e0acc80039b82b3201ce6e010c80739b8000a0001230002bac748c0000000060174280001800000eb1c60000280075a4
noncomputable def c3135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560e6ecd9002039bb36400058e32812ae8000dc54056006ecd94d3339ce6e0aba00002814d3239ce6e0accce739b8043339ce6e00000003281
noncomputable def c3135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72090073528) c3135tll c3135tlr
noncomputable def c3135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9a4e7376501520000e08a9a0e73765015939cdd940084e73765015801cdd940560e73765015939bb3640084e6ecd92a6939bb3640080e73765
noncomputable def c3135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15339bad4c002ce6eb33000139bad0c055806eb53000b37598980028dd662e0001375a0580558000a1e0153375a8780028e6eb33
noncomputable def c3135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81617794) c3135trl c3135trr
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728548961497) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26eb4e731ce601ce7370e6e00dceb1c0018000), (unpackWindows 8 3 5 0x2ae854d000800ac015602a40028000), c3135t⟩
theorem c3135tll_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tll.values = true := by
  decide +kernel
theorem c3135tlr_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tlr.values = true := by
  decide +kernel
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72090073528) c3135tll c3135tlr (by decide +kernel) c3135tll_closed c3135tlr_closed
theorem c3135trl_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135trl.values = true := by
  decide +kernel
theorem c3135trr_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135trr.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81617794) c3135trl c3135trr (by decide +kernel) c3135trl_closed c3135trr_closed
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728548961497) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 777036677
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c7c3c00c0c3030f0cfc
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfc32f3c40cdc337c0e
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 841036677
noncomputable def c3137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f1c0370313ff3ffc03c7cfc0ff0c3c00c0c3033f33fc
noncomputable def c3137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccfc0e3338cf2c337c32f3cbcce
noncomputable def c3137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3137tl c3137tr
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3137t⟩
theorem c3137tl_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tl.values = true := by
  decide +kernel
theorem c3137tr_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tr.values = true := by
  decide +kernel
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3137tl c3137tr (by decide +kernel) c3137tl_closed c3137tr_closed
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 1033036677
noncomputable def c3138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccccf00e3cc3bc0cd003c7c0f13c0cb3cfccc3f03cfccc0f00030cc0c0303c0c3f3c031
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3138t⟩
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138t.values = true := by
  decide +kernel
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 1161036677
noncomputable def c3139tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc33cf000fc333f0cccc33f30000c33030cf0c330f0
noncomputable def c3139tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfc0c3f330fc0f3f3333ccc0f03c3ccf0f33f3c
noncomputable def c3139tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c3139tlll c3139tllr
noncomputable def c3139tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c7cf31003c7c0f1f00c7cc31ccff03ffccfff3c331
noncomputable def c3139tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0df00340c0dc3037000d03fc7cff100034c00d
noncomputable def c3139tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3139tlrl c3139tlrr
noncomputable def c3139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3139tll c3139tlr
noncomputable def c3139trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cbc3cdf3f34f032f3c37c0cd30c37c30d33c37cccd
noncomputable def c3139trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30e3ffc8f00e3f038fcf23fcc800f23c3c8f3f2
noncomputable def c3139trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c3139trll c3139trlr
noncomputable def c3139trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3b3cce3f338f3cecc338f0ce0033bc0ce0c3383cce
noncomputable def c3139trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33cf0ccfc333ccccf033f00cc3033cc0cc3c33
noncomputable def c3139trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c3139trrl c3139trrr
noncomputable def c3139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c3139trl c3139trr
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c3139t⟩
theorem c3139tlll_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tlll.values = true := by
  decide +kernel
theorem c3139tllr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tllr.values = true := by
  decide +kernel
theorem c3139tll_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c3139tlll c3139tllr (by decide +kernel) c3139tlll_closed c3139tllr_closed
theorem c3139tlrl_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tlrl.values = true := by
  decide +kernel
theorem c3139tlrr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tlrr.values = true := by
  decide +kernel
theorem c3139tlr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3139tlrl c3139tlrr (by decide +kernel) c3139tlrl_closed c3139tlrr_closed
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3139tll c3139tlr (by decide +kernel) c3139tll_closed c3139tlr_closed
theorem c3139trll_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trll.values = true := by
  decide +kernel
theorem c3139trlr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trlr.values = true := by
  decide +kernel
theorem c3139trl_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c3139trll c3139trlr (by decide +kernel) c3139trll_closed c3139trlr_closed
theorem c3139trrl_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trrl.values = true := by
  decide +kernel
theorem c3139trrr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trrr.values = true := by
  decide +kernel
theorem c3139trr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c3139trrl c3139trrr (by decide +kernel) c3139trrl_closed c3139trrr_closed
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c3139trl c3139trr (by decide +kernel) c3139trl_closed c3139trr_closed
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 3849076677
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fd00c703103c4c3c33f0cf000c0c30f3c3cfc
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00ef038c0ffff70320ff73fd3ff7c32
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 73116677
noncomputable def c3141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c40fc00c0c3030f30fc
noncomputable def c3141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc0e03f70fdf0cbc0e
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3141t⟩
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  decide +kernel
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 137116677
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fc0ec3f7c320f0f0f1c0c40f133f003030c0c3cf3f00fd
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 201116677
noncomputable def c3143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f703103c70f133f3cfc00c0c3030f0031
noncomputable def c3143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0c30f0f3c3033b0cef0c800ef0380c3
noncomputable def c3143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3143tl c3143tr
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3143t⟩
theorem c3143tl_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tl.values = true := by
  decide +kernel
theorem c3143tr_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tr.values = true := by
  decide +kernel
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3143tl c3143tr (by decide +kernel) c3143tl_closed c3143tr_closed
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 393116677
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf38f3c33cfcbc0fd3c0c8f00ef00c430fc0fff0303c000c330300fcf000f1
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 521116677
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc4c0fdc03c403f1c0fc730fcf00c4303c000c330300c3f000f1
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c33cf0c3f0ecfc3833c3c3c38cf0e3c0c8f00e03c3bcf0e
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 2) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 713116677
noncomputable def c3146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfc0ec3f7c320fcf0f1c0c40f133f003030c0c3cf3f00fd
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3146t⟩
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  decide +kernel
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 841116677
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d33f3cfc00c0c3030f3031
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f338cf3f0cbc0e333bcf3
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 1033116677
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf38f3f3f03f4f0323c0383ffcf00c4303c000c330300c3f000f1
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 2) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 1161116677
noncomputable def c3149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c433fc0fff0303c000c3303003fc030fc
noncomputable def c3149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c3fdf0ff7c0fd03fc7c03d303f403fd
noncomputable def c3149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3149tll c3149tlr
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcc0ff30ffcc33f33ff38f0f33cfcc0fce0cf38f3ce3c03bcffd3c0c80ff23c3383fce
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3149t⟩
theorem c3149tll_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tll.values = true := by
  decide +kernel
theorem c3149tlr_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tlr.values = true := by
  decide +kernel
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3149tll c3149tlr (by decide +kernel) c3149tll_closed c3149tlr_closed
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 1292236677
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0c3f0f0fc3f0f0000c3c0f03c3c003f0
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f3f1fcfc7f3fcfc3f033fc3cff000f1
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cb0032f00c8f3cd3ffc7fff10cf37f3cd
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3c3f0f3fc3ff0ce3c03bf00e3c3380f0f
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 2572236677
noncomputable def c3151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e03c3c33cdf00c8f0320c3f000f1000c0f0f00c0f003f1
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3151t⟩
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151t.values = true := by
  decide +kernel
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 3852236677
noncomputable def c3152tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13451ef3dc04e527bcf7015949ef3dc0a6527bcf7000001ef3dc000000000600002800048c000a001da900549ef3dc0
noncomputable def c3152tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13454f73dc04e533dcf701594cf73dc0a6533dcf7000004f73dc02a687bcf70329a1ef3dc0a2a87bcf700054cf73dc0
noncomputable def c3152tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1461663514048) c3152tllll c3152tlllr
noncomputable def c3152tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x568007bd0a652001ef413450007bd05514001ef413948007bd02a693dcf70329a4f73dc0a2a93dcf7015948007bd0
noncomputable def c3152tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9ccf734ec4d327bcd3b154c9ef34ec000b3dcd3b329c9ef34ec5532001d3700029ef34ec2a727bcd3b28ac9ef34ec
noncomputable def c3152tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326205400284) c3152tllrl c3152tllrr
noncomputable def c3152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1461714369984) c3152tlll c3152tllr
noncomputable def c3152tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ac80f77250001b9eca04a9c80f7725ca7203ddc940000003281a2b33dcd3b134ccf734ec55333dcd3b00005e7b281
noncomputable def c3152tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9cee7b7254d3379edc9554cde7b725000bb9edc9729cde7b725553203ddc94002de7b7252a7379edc968acde7b725
noncomputable def c3152tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326206383909) c3152tlrll c3152tlrlr
noncomputable def c3152tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28aa5e7bca9a2a803df2a4a9a5e7bca9ca6979ef2a4a9a00f7ca9a2b3b9edc9534cee7b7255533b9edc9729a00f7ca9
noncomputable def c3152tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15455e7bcd1565379ef346994de7bcd14d1579ef344054de7bcd1ca69b9ef2a68aa6e7bca9000a03ddcd5394de7bcd1
noncomputable def c3152tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728649677993) c3152tlrrl c3152tlrrr
noncomputable def c3152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3478099834661) c3152tlrl c3152tlrr
noncomputable def c3152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3478067295468) c3152tll c3152tlr
noncomputable def c3152trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xada000038201520000e0b29a0000382a2a80000e093456e7bcd14e53b9ef345594ee7bcd1a653b9ef3455456e7bcd1
noncomputable def c3152trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x154800f79baca6003de6ea8a800f79ba4d2003de6e800800f79ba4d1400028795450000a1e015a0002878a9800f79ba
noncomputable def c3152trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857361213982) c3152trlll c3152trllr
noncomputable def c3152trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a86e7b9ba0021b9ee6e8a986e7b9baca61b9ee6e93485e7b9ba2a6179ee6eb2985e7b9baa2a179ee6e95485e7b9ba
noncomputable def c3152trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1394de7ba4e4d1403de93954500f7a4e015379ee93959480f7a4e5521b9ee6e805480f7a4e4e5203de93a99480f7a4e
noncomputable def c3152trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325113260474) c3152trlrl c3152trlrr
noncomputable def c3152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2246556090) c3152trll c3152trlr
noncomputable def c3152trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15456e7ba4e5653b9ee93a994ee7ba4e4d15b9ee938054ee7ba4ea65379ee9393455e7ba4e551579ee939394ee7ba4e
noncomputable def c3152trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eee8172a693dcd5bb29a4f7356ea2a93dcd5bb29a1ef356eca68001d57a8aa000755e2a687bcd5ba8aa1ef356e
noncomputable def c3152trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728533857630) c3152trrll c3152trrlr
noncomputable def c3152trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28aa1eee86755147bba19ca9a1eee867ca687bba19e9949eee86701527bba19d3949eee86756527bba19d3451eee867
noncomputable def c3152trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2a93dba19ca9a4f6e867ca693dba19d3454f6e8674e533dba19d594cf6e867a6533dba19d5454f6e867
noncomputable def c3152trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22766086247) c3152trrrl c3152trrrr
noncomputable def c3152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83290135) c3152trrl c3152trrr
noncomputable def c3152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483070749262) c3152trl c3152trr
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22798646481) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b9eef3d80f79ee67bcc0038000), (unpackWindows 17 3 5 0x2a994d33456729c9539a2a994d0a9a00ad55149a2a994ab294e5202a40028000), c3152t⟩
theorem c3152tllll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tllll.values = true := by
  decide +kernel
theorem c3152tlllr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlllr.values = true := by
  decide +kernel
theorem c3152tlll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1461663514048) c3152tllll c3152tlllr (by decide +kernel) c3152tllll_closed c3152tlllr_closed
theorem c3152tllrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tllrl.values = true := by
  decide +kernel
theorem c3152tllrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tllrr.values = true := by
  decide +kernel
theorem c3152tllr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326205400284) c3152tllrl c3152tllrr (by decide +kernel) c3152tllrl_closed c3152tllrr_closed
theorem c3152tll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1461714369984) c3152tlll c3152tllr (by decide +kernel) c3152tlll_closed c3152tllr_closed
theorem c3152tlrll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrll.values = true := by
  decide +kernel
theorem c3152tlrlr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrlr.values = true := by
  decide +kernel
theorem c3152tlrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326206383909) c3152tlrll c3152tlrlr (by decide +kernel) c3152tlrll_closed c3152tlrlr_closed
theorem c3152tlrrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrrl.values = true := by
  decide +kernel
theorem c3152tlrrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrrr.values = true := by
  decide +kernel
theorem c3152tlrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728649677993) c3152tlrrl c3152tlrrr (by decide +kernel) c3152tlrrl_closed c3152tlrrr_closed
theorem c3152tlr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3478099834661) c3152tlrl c3152tlrr (by decide +kernel) c3152tlrl_closed c3152tlrr_closed
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3478067295468) c3152tll c3152tlr (by decide +kernel) c3152tll_closed c3152tlr_closed
theorem c3152trlll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trlll.values = true := by
  decide +kernel
theorem c3152trllr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trllr.values = true := by
  decide +kernel
theorem c3152trll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857361213982) c3152trlll c3152trllr (by decide +kernel) c3152trlll_closed c3152trllr_closed
theorem c3152trlrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trlrl.values = true := by
  decide +kernel
theorem c3152trlrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trlrr.values = true := by
  decide +kernel
theorem c3152trlr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325113260474) c3152trlrl c3152trlrr (by decide +kernel) c3152trlrl_closed c3152trlrr_closed
theorem c3152trl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2246556090) c3152trll c3152trlr (by decide +kernel) c3152trll_closed c3152trlr_closed
theorem c3152trrll_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrll.values = true := by
  decide +kernel
theorem c3152trrlr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrlr.values = true := by
  decide +kernel
theorem c3152trrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728533857630) c3152trrll c3152trrlr (by decide +kernel) c3152trrll_closed c3152trrlr_closed
theorem c3152trrrl_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrrl.values = true := by
  decide +kernel
theorem c3152trrrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrrr.values = true := by
  decide +kernel
theorem c3152trrr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22766086247) c3152trrrl c3152trrrr (by decide +kernel) c3152trrrl_closed c3152trrrr_closed
theorem c3152trr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83290135) c3152trrl c3152trrr (by decide +kernel) c3152trrl_closed c3152trrr_closed
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483070749262) c3152trl c3152trr (by decide +kernel) c3152trl_closed c3152trr_closed
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 2) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22798646481) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 7692236677
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd0c3f03cfc003c4fff00c0f0f0f0000c00c303f3c03c3c
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0e03c3fcff23c038fc0ef3cc8ff323c0cbcc323f0cbc3f2
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 10252236677
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff3400f10c3f03cfc00fc4fff00c0f0f0f0000c000f03f3c03c3c
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc380f0ff3fc8f00e3f03bcf323fccbcc323c0c80c323f0cbc3f2
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 15372236677
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f1fcfc7f0fc003c433f10c0f030fc000c0f0f0fc3c0f0fc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f3c0c8f00e3cf37f3cdf00cbf00e
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 2) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 16652236677
noncomputable def c3156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f100fc703f1003c70ffc33ff300f1cc3f0303c0c3f300f0000c000f03c3c00ffc
noncomputable def c3156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cfccf3fccf38c0ce0cf380f3fc003833f2ccfcbc032ccf3400323c0c8f00e
noncomputable def c3156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3156tl c3156tr
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3156t⟩
theorem c3156tl_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156tl.values = true := by
  decide +kernel
theorem c3156tr_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156tr.values = true := by
  decide +kernel
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3156tl c3156tr (by decide +kernel) c3156tl_closed c3156tr_closed
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 20492236677
noncomputable def c3157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3f03cfc003c4fff0000c0f0f0033c0303c
noncomputable def c3157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcf00e3fc3bc3f20ff37c0323c0cbcff2
noncomputable def c3157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3157tl c3157tr
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3157t⟩
theorem c3157tl_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157tl.values = true := by
  decide +kernel
theorem c3157tr_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157tr.values = true := by
  decide +kernel
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 2) c3157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3157tl c3157tr (by decide +kernel) c3157tl_closed c3157tr_closed
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 21772236677
noncomputable def c3158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x568007bd0cb727bbb7129948007bd06d14001ef400029eeedc400000000600002800048c000a001da90adc9eeedc4
noncomputable def c3158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb6803df2a5b4c80f77252b6803df2a40000003281000a7bcdbb0adc9ef36eccb727bcdbb00005dd1281
noncomputable def c3158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875961214172) c3158tll c3158tlr
noncomputable def c3158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x568000a1e2b680000e0a9948000a1e6d14000287b29a0000382015b7747345b96ddd1cd101520000e0a8aa0000382
noncomputable def c3158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb687bba39c0001eee8972b687bba39cada000755e6e7603de6e805680f7a4e6e5a03de93b2da000755e
noncomputable def c3158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099729338) c3158trl c3158trr
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102197) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bb80038000), (unpackWindows 11 3 5 0xda672dc95b9cb6856d1b9680ad6d154ca40028000), c3158t⟩
theorem c3158tll_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tll.values = true := by
  decide +kernel
theorem c3158tlr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tlr.values = true := by
  decide +kernel
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875961214172) c3158tll c3158tlr (by decide +kernel) c3158tll_closed c3158tlr_closed
theorem c3158trl_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trl.values = true := by
  decide +kernel
theorem c3158trr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158trr.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099729338) c3158trl c3158trr (by decide +kernel) c3158trl_closed c3158trr_closed
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 2) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102197) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
