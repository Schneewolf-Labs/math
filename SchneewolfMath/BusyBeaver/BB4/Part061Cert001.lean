import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c133M : Machine 4 := unpackMachine4 2946333527
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3cf3003c00000c0033033c0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313ff3ffc00c43fcc3f0cfcf3f33fc
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f733d3cf7f3d00f703dccc4f31fcc433d
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff00fc0ff33cff230c8cf2f3cbff2
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 2946349527
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31f00f400fcf03f00031fcf00303c0000003c03cf03303c
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33cf3f2fcfc8f0030c0cb3032cfcf4ff3dffcf433f2
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 2946357527
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f310ccf000fc033f3c03c0c0f0fcc000000f0c000f03c33c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33cfccf3c30f3cc33f30f30033c00c3032f0cf4333d0cfcb30c3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0x3c3f00), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2946373527
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc400fc033f003c000000f0c03f300303c
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf0033c33c3032f00f7c33d0ccf433f2
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2946397527
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40cfc000c4333c0000003c00c0f000fc
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cfcc33c33cf003f0cf430320cfc8f0c3
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 4232645527
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b980002e84055ce34cb95b98044e370000000228100013888a0400280089ac2adc89c68c00000113894000000004000002271100732e00226732b72271a30
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5581137475e56044dd1f2bca2715d265ce000100c05580004032adc002193b2b7000864e732e0000e08002800058a000a89c5628abca2715d2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620761070777) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22689c40040000), (unpackWindows 10 3 5 0x32bc9579732f95b8ab72dcc5e5602ac0028000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620761070777) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 4239045527
noncomputable def c139tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb48be290a9bd22f8a42a6ef8be292e9bbe2f8a462aef8be29000045f1794000a001a2900003e2f100000000004000001a2f10000000345e50002be2f8a4
noncomputable def c139tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5800524a2e9600149282a5948be4a2e96522f928629948be4a0a963e2f928ba58f8be4a2e9b80148a462af48be290a9b80148a462ae00522918a63e2f928
noncomputable def c139tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202923821220) c139tlll c139tllr
noncomputable def c139tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400045e228155d20a45f712c502917dc53140a45f714c545f17dc01520a45f71574c5f17dc015317c5f71374c5f17dc4b1517c5f7137482917dc
noncomputable def c139tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048a000a68bd2295748292bb14b140a4aec54c50292bb1531517caec40548292bb14dd317caec5574c5f2bb14b1517caec53748292bb1
noncomputable def c139tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22756142001) c139tlrl c139tlrr
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827811624) c139tll c139tlr
noncomputable def c139trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5948bd51ae96522f5462a58f8bd51ae963e2f5466298f8bd518a961a2f546ba5868bd51ae960006546000b48bd228a960006546629800195198a61a2f546
noncomputable def c139trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6f48bd3298abd22f4caba6ef8bd3298abbe2f4ca2a6f48bd32ae9b9a2f4ca62ae68bd3298a600145462a58005151ae9600145462a6e68bd328a9bbe2f4ca
noncomputable def c139trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693913904454) c139trll c139trlr
noncomputable def c139trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15317c58fd374c5f163f55d203458fd2c500d163f531403458fd4c50000a1b015203458fc0548000303ba6e00513298ab80144ca4b14000286d37480d163f
noncomputable def c139trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c50000a535314000294d4c5029163f4dd2000294d5748000a534dd20a458fd574829163f4b1517c58fd4c545f163f01520a458fd2c5029163f
noncomputable def c139trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474455082559) c139trrl c139trrr
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936563914) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736294026) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052317c4068d22f7c5e68bc0030000), (unpackWindows 13 3 5 0x3157ba6e54dd8a65d2c2a58a6292c52ae94dd202a40028000), c139t⟩
theorem c139tlll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlll.values = true := by
  decide +kernel
theorem c139tllr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tllr.values = true := by
  decide +kernel
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202923821220) c139tlll c139tllr (by decide +kernel) c139tlll_closed c139tllr_closed
theorem c139tlrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrl.values = true := by
  decide +kernel
theorem c139tlrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrr.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22756142001) c139tlrl c139tlrr (by decide +kernel) c139tlrl_closed c139tlrr_closed
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827811624) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trll.values = true := by
  decide +kernel
theorem c139trlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trlr.values = true := by
  decide +kernel
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693913904454) c139trll c139trlr (by decide +kernel) c139trll_closed c139trlr_closed
theorem c139trrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrl.values = true := by
  decide +kernel
theorem c139trrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrr.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474455082559) c139trrl c139trrr (by decide +kernel) c139trrl_closed c139trrr_closed
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936563914) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736294026) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 4248645527
noncomputable def c140tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb48be29000280068a4000af8be29000000d1794000000004000001a2f1000000f8bc40000045f1794
noncomputable def c140tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9de717c5f70054c5f17dc4de717c5f70a9b80148ccbceef8be330a9bd22f8ccbcef48be332f3b80148cc
noncomputable def c140tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729001687244) c140tlll c140tllr
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaf8bd228002800048a000a68bd229379828abb19de717aaec4054828abb19de60a2aec4054c5eabb14de6032aec677980cabb100011788a0537982917dc9de60a45f7000000022810152032aec5379c5eabb1
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685489116) c140tll c140tlr
noncomputable def c140trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbcef48be6aaf3bbe2f9aa2a6f48be6aaf3b9a2f9aa2a6e001a6aaf3b80069aa2a6e68be6a8a9bbe2f9aa
noncomputable def c140trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5948bd518a963e2f546bcd8f8bd518a961a2f546bcee00526a8a960006546bcd8001951af361a2f546
noncomputable def c140trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936565162) c140trll c140trlr
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9de6000294e779829163f4de6000294c054829163f4de717c58fe779c5f163f4de60a458fe77980d163f015203458fd37980d163f4de6000286ca960014546bcd8005151805480003039de6000286c054c5f163f
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3244397098310) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757265546) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052317c4068d22f7c5e68bc0030000), (unpackWindows 7 3 5 0x179dca9bcef34de602a40028000), c140t⟩
theorem c140tlll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlll.values = true := by
  decide +kernel
theorem c140tllr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tllr.values = true := by
  decide +kernel
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729001687244) c140tlll c140tllr (by decide +kernel) c140tlll_closed c140tllr_closed
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685489116) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trll.values = true := by
  decide +kernel
theorem c140trlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trlr.values = true := by
  decide +kernel
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936565162) c140trll c140trlr (by decide +kernel) c140trll_closed c140trlr_closed
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3244397098310) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757265546) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 4251845527
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0c3f0fc3c3ccf0ff3c0c0f0f03c0000003c003f003c3c
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f20ffc8fc323ccc8ff320c0c8f03200ff0003103cc43c32
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc03ff00fcfce3c00ff003f033bcccef303bc30ef3c3bc3ce
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3fffc33c33cfccffc30ffcc3fcc0cff03ffc0ff3c3
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 4255045527
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c33c30320cfcbc00e003f000310000003c00c0f00f31
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 4287045527
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40cfc000c4333c0000003c00c0f000fc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cfcc33c33cf0030cfcbc03ef0cf8f0c3
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 5506245527
noncomputable def c144tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x148a165c500058593c90940031c50250859714000193cb140000000800000f2c20000018f2c50014018f24
noncomputable def c144tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x96c07a15c25b859857146e16615c5db859857146c04a15c52201e7141788079c5025b012857176c04a15c
noncomputable def c144tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 101100969040) c144tlll c144tllr
noncomputable def c144tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1b5d98596c14966165b105198596c89466165b225128596c5db01e857052528596c4144a165b1b5d28596c
noncomputable def c144tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x41465c6e24524c71b4114965c6d040000085014147a165b2251e8596c6d77a165b0000b08501
noncomputable def c144tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22110820716) c144tlrl c144tlrr
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 87711785308) c144tll c144tlr
noncomputable def c144trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x146e1657720053cb242896c03177225b8595dc9b5de71b896d765c6e25051e71b8989479c6e2401400090a
noncomputable def c144trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x25000650fc52593d02f6d700048cd050000c1b51b01e5dc976c079772149000180c52463d02f
noncomputable def c144trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 100631205746) c144trll c144trlr
noncomputable def c144trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2251e86267894661899db5d9862674147a1899db5d286267894000792d0512862678944a1899d051986267
noncomputable def c144trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x5e201e521d78a16548752201e521d78804948789400079edb5c001e7b522012521d48a165487
noncomputable def c144trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 117539627623) c144trrl c144trrr
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 39763465279) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 147397745545) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x7a16614a101e85901264f18f00c3cb006000), (unpackWindows 12 2 6 0x5e25225db51b25b6d7894414250149005000), c144t⟩
theorem c144tlll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlll.values = true := by
  decide +kernel
theorem c144tllr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tllr.values = true := by
  decide +kernel
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 101100969040) c144tlll c144tllr (by decide +kernel) c144tlll_closed c144tllr_closed
theorem c144tlrl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlrl.values = true := by
  decide +kernel
theorem c144tlrr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlrr.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22110820716) c144tlrl c144tlrr (by decide +kernel) c144tlrl_closed c144tlrr_closed
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 87711785308) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trll.values = true := by
  decide +kernel
theorem c144trlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trlr.values = true := by
  decide +kernel
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 100631205746) c144trll c144trlr (by decide +kernel) c144trll_closed c144trlr_closed
theorem c144trrl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trrl.values = true := by
  decide +kernel
theorem c144trrr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trrr.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 117539627623) c144trrl c144trrr (by decide +kernel) c144trrl_closed c144trrr_closed
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 39763465279) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 147397745545) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 8066245527
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c433130c8f3c00003c030f00fc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc33fcbc03fc0ffc3
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 10629445527
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c403130c4ffcf3f03fcfff00fc30f3c3c0f00000c0030c0cf00cfc
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ff0ef038f0ef00fff2f3c8ff2f0c8f31fcc4c3233c8c0e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 10645445527
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fc00c433100f0c3c00000c00f00f3c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ffc3f03ff0ff00ff033fc8c0e3c3bcc3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 10651845527
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3233c803200c433130c8c3c3cf03c000000c000f00fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff30ffc3fc3fc033c0cf0e0038c0e300ff03
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 10655045527
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3233c803200c433130c8c3c3cf03c000000c000f00fc
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0fff0c00ffc3cf03fc0cc033038f0ef00fcc3
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 10667845527
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33130cbffc0ff0ffc00c40fc33f0c3c00003c0f0f3cfc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcffcfbc03f03cc3ef0f8ff233cbcf2ffc8f3e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 10671045527
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c8f323cf00fc00003c030f0031
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffc0fcc330f8f3ef00ffc3
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 10677445527
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c8f323cf00fc00003c030f0031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffc0fcc330f8f3ef00ffc3
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 10683845527
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3fc803e33c8f3203c83f20cc40fc00c4c3c00003c03cf0c32
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcc3ff0fc033cf80fefc0fc0f
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 10687045527
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3233c8c3200c43310cc833c3cf03c000000c030f00fc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3ff0fff0fc0f033ccc3f30fc0330f8f3efc0cfc3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 11906245527
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f323cf00fc00003c030f0031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fff0c00ff00ff03f30cc0f
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 14466245527
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffcfc3f033fc3cff3f03c003f00fc00000003c00c0f0f0fc
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ff23c00cf0ff03cc430323fff3fffc000c433f2
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 15746253527
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff003c0cf00fc0c300cc000030000303cc0
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03fccff0ffcc3f0cfc30f3c3c03f3cfc
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33430d3c37f0d3cc7f3130c7c310cc7c0d
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcfff3c8ff230cbc3233cbff2
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 15746277527
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3400fc000c40f31fc00003c00000030003c000303c
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3000fc0033c00c33f23c037f00d0c0c80003
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 15746293527
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf03c3c3f0f0303c0000003c003f00f03c
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0340f31fc03403fc003f030fc0f3f00031
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc830320f0cbf3cdffc37f0cdff337ffcd
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcfcff3cffcff033c00cfc033cc0cf0ff
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 15746301527
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00cf0ff0c0c8f00dfc03433f200034003103cc4303c0000003c0003f0300d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 15746333527
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31f0c4ffcf3f03fcfff3c3c03f03c00003c0030f0cfc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcbc03f0fcc32f0cbcfd30f7c3dfff4cf2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 15746341527
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f00fc3f30cbc32f0f7cfdfff4cf2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 15746357527
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f00fc3f30cbc32f0f7cfdfff4cf2
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 15746373527
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff2f00fc3f30cbc32f0f7cfdfff4cf2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15746397527
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c310cc7ffc0ff0ffc00c40fc33f0c3c00003c0f0f3cfc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fccf23fc8c32f3f7ffdf0cbc03
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 17045445527
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00003c030f0f3c
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c80310ff0ffcfff0331
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c166tll c166tlr
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fffc3fc0fcc3f0fffcefc3bcceffc8cf2f3c8ff2f03bc03
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 17051845527
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc00f0c3c00000c00f03c3c
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3200c43310ff0ffcfff0032
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38f0efc3bcce0038c0ef3c8ff2ffcbc0e
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcc3f00cf03fc0ffc3
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 17055045527
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c4ffcfff0331f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcffcceff3bff2f3c8ff2f03bc03
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 17067845527
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f3fcbc3e30cbc3233cbcfe
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 17071045527
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f3fcbc3e30cbc3233cbcfe
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 17077445527
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f3fcbc3e30cbc3233cbcfe
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 17083845527
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c4ffcfff0331f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc03f0ffcff3ffbcfe0ffbc3e0fc8ff233fbffe
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 17087045527
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffcfefff8ff2f0c8cf2f0fbc03
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 18306245527
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00003c030f00fc
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fccf200c433130c8ff2
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 20866245527
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcff230c8cf2f00c0310ff0ffc03f00000f00c3c33f0331
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 22146261527
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e2a8bbf0b6b8aa2efc2dc7180003684000000228100017888a04002a2efc2dae388bc64c00028008bac2e388bc64c000001178940000000040000022f1100e3360022e731c601178ec
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156045df1f15581177c766ce000100cb8aa2f15caae2a8bc57280558000403000a000162b15c5e32af1e3360000e0ab8e000865dc570045f8f4b8e000865d017178cabc4002a2f158a
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24697208381) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22e8bc40040000), (unpackWindows 10 3 5 0x2b8e171ce3378ae005c57152e2b8e300028000), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24697208381) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 22146341527
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c310cc7ffc0ff0ffc00c40fc33f0c3c00003c0f0f3cfc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcbc03f0fcc32f0c8ffd33f7cfdfff4cf2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 23435845527
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x257900d1a68bde403469a005900d1a682cb4001a392f2d00068e42de403469a0b2d00d1a28bcb403468a000000d1794000000004000001a2f100000a001a2925a500068e4
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f791a34be9000a0001228b791a34be9bdee68d2f240591a34be995e468d2fa6f2b9a34bc92dee68d2f2405b9a34bc900011788a040029a34bc92cae68d2f2657b9a34bc9
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f790006d36016403474d8b790006d36bdee03364980029a2d92695e4001b4daf2b80cd9262dee033649805b80cd9269694000326af2d0000c9a2cae033649a57b80cd926
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x257480066c7bdd20019b1c05480d16bfd2b20000c0e5ac80003032dd20019b1e57b80d14d2bdee034534af2b80d14d2016e0345348b2b80d14d22dee03453480548000303
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767993865542) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698545290) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a268bc0030000), (unpackWindows 15 3 5 0x17968b2d5ef795ee5bdef2b9657016f7bca57916f201652d280028000), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767993865542) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698545290) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 23439045527
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc4c3233c80fc00003c030f0031
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3bc03c0ff0ff
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 23445445527
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fc00c433130f033c00000c00f00f3c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffffc3f0fff3ff00ff033fc8cce3f3bcc3
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 23451845527
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3233c803200c433130c8c3c3cf03c000000c000f00fc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff30ffc3fcffc033c0cfce0c38cce300ff03
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 23455045527
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff203380f230c8f3233c80fc00c4c3c00003c03cf0331
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcc3ff0c3033f3bc03fc0cc3f
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23461445527
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff3fc8cfe0cc4c3233c8ffe
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 23467845527
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3f8ff2f0c8cf2f0f8ffe
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 23471045527
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff8ff233fbc0330c80310cc4c3c00003c003f0cf2
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 23477445527
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe3fc8cfef00cc3200c433103f00000f00c3c0ff0cf2
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23483845527
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c80fc00003c030f0031
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc0333f83fe3ffbc3f
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 23487045527
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8cfe33c8c323cc83f200c4f3c03f03c0000030030f0331
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3c3ff0ff033ffbc03f30fc3f
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 24706245527
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff20cc4c323cc8f3c03f03c0000030030f0031
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 386261547
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030334c3200c400030f000d
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 415069547
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c00e000c0cd0000c3c00c4c32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 447069547
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcc3f00c03e0cfbf0330c80310334c3c00003003cf0f32
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1666277547
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc0300c400030f00cd
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 2946277547
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc0300c400030f00cd
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 5506277547
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c0cd0000c3c00c4c32
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 8066277547
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc0300c400030f00cd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 9346277547
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30cbc0300c400030f00cd
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 11906277547
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c0cd0000c3c00c4c32
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14466277547
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32000fc0300c400d0000c0030f00cd
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 15746277547
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03f30c8ccdf337c32033703130c7c3c0000c3c00c70cd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 17026277547
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30cbc0300c400030f00cd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 20866277547
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340310cc40cd30f0cfc00000c00f00ffc
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffc03f33c8ff2f00fc3f
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 24706277547
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030fc03fc0fcc330c80310334c3c00003003cf0f32
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 386293547
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc323ccbc033cf0031000030030f00cd
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1666301547
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3c3c3cf30c00003000cc00c3c
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034f3130c7c310cc7f31
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c205tll c205tlr
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcc3f03fc0333cbcf2fc0cf3230cbc323334f0dfc340cdf337f32
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 2946301547
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc403313ccc4003100000303ccc0f3c031
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0033c03c30f2f03343032cc0cbf0f2
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 5506301547
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d0cc7f3c00c400df0f3f0030f3c000000c003c00f3c
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff30fc0ffc0fc03cc0f0c333c8c323cc8ccdfc340cdf337003
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8066301547
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8cf2f00c3310000c3c00c40cd
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 9346301547
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03c0cd30c8cf20cc400d0000c3c00c4c0d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 11906301547
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003c0cd30c80310000c3c0cc4cf2
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14466301547
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034331fcf00310034c3cf0f3f000003c00f300f3c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff0333cbc03f30fccd30c80cd3c37f0d3334f32
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 15746301547
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd4aae28100005abb52ac4000000000228100000022ae2812c5b9022b2ac400000000001002c5b900008a9c0000500008aac2c5b9acab2ac4
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x162d455dacc9000b1acaaed3500005455dab4500005955dab450162d00000ca100000001157150000076a5571500000abb56715000b1022aed35
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1991041665) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2c5b9022ae8ea00005001158ba0000576a558ba00005abb568ba2c5b9000003820162d001157650162d456557650162d95655765000050000058a
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb1955da95b000b1000086d7000b1abb526d7000b1455da95b8b7314565593b8b72700000403000ab000004038b7310011593b8b7319565593b
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 780351209924842) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 24385035283657) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x955da455daabb5676a55956554565500115abb52acab2022b2acaae022ae0000800000), (unpackWindows 5 4 5 0x2c5b9000b10162d0000500000), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 3) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 3) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 3) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1991041665) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 3) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 3) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 3) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 780351209924842) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 3) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 24385035283657) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 17026301547
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37f3c00c7c3c0000c3c3cf0331
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff03f3cbc03f30cf32fcc8c323337ccdf0c8cf2
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 18306301547
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0034c0df037f3c00c7c3c0000c3c3cf0331
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffc03fc0fcc330c8f320334ccdf334cf2
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 20866301547
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fc8c3233cbc0303340310cc4cfc0000c3c3ff03cd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 22146301547
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcc3f0ffc033cc8cf2fc0cccd0c340cd00c400030f0f3c0cc4c32
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 24706301547
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80cd30c8f323cf0031000030030f0331
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 392709547
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd000c4333ccccf3303c00000303c00cf0c031
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc33f30c30c3ccc38f0033c30f3332cc03803320c0cb30320ccc8330e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 399109547
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c800d00c40f10334c3c0cf0f000000c0000f0f3c
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c0ff03c30cc03f00cf0e3cc8c0ec00f303
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 405509547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c433c000003c30f0f3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330cf0e0cc8f32303bc03
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 408709547
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd0cf0f3c000003c30f0031
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33c38c030cc8f32303bc03
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 424709547
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0c337f0f10c3c4f0f1033c4033c000c4f03c00000303cfc0f3f031
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0030c30ff33e0ccf8f33e3c00cf03efc0fbf032fc334303200cc8033e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 431109547
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330cf3e3cc8c3ef00cc3203c40cd3cf000030f033c00c4332
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 437509547
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd30c803103c43f13cf00fc0000c3c0cf03fc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc333f8ffe3cc8c3e3cfbc03
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 386317547
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf32f00c30300c40cd0000c3c3cf0c32
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 386333547
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cbc0300c400030f00fd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 386341547
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32f00fcfd03f4cfd30cbc3130f7c3c0000c3c00c7c3d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1666357547
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30c8cfdf3f7c32f0c403130c4c3c0003000f0f00fd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2946357547
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f4c32f00f0310000c3c00c40fd
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 11906357547
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000fc03003c0fd0000c3c00c4c32
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 14466357547
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310003c0030f0c3d
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 15746357547
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f3f4c32f00fc3103f7c3c0000c3c00c4cfd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 17026357547
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30cbc32f00c0fd33f7c3c0000c3c00c7cfd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 18306357547
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400030f00fd
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 22146357547
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400030f00fd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 24706357547
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0cf3203f4c323cf00000c00c3c00c7c03
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
