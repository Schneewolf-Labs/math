import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c537M : Machine 4 := unpackMachine4 746299257
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dc3073c1c034f013004301cc040c1
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc08002c3343cdcf37002
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc333c0f8033c0cf333
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 765499257
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x48f54c74002e3d531d12c8ce739e84b2239ce7a2ec88e739e8bb2339ce7a2ec880039e84b2201ce7a0068800050c000000006022c880001804b22000e7a2ec880739e8
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x960e73d4505d839cf5140960073d45002f39ea8c4d160003d4505d801cf5140048e7aa31002e39ea8c40000003201002f3d531d0d15000020101a201ea8c4004ce7aa31
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1291144308) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4f54ede00123d39988068800462a00000190c080004f54ea6000c3d53b1817c0e7a751027139e9d4417c007a75105d939cf51409c007a751027039e9d4417c4e7a751
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25939ea2ec1764e7a8bb05d801ea2ec0960e7a8bb05d839ea2ec00300038930001aa76e6c0006a9d48300133d3998800bcf4e6623458000224c096007a8bb
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103057506) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40347581765) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273d0e7a00f53d507aa4e731ce601cc0018000), (unpackWindows 8 3 5 0x2e03441761a2c025800240030000), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1291144308) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103057506) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40347581765) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 704707257
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3cc08c020c08f0203340c1c304c0c00c0c30c0070cd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 1984715257
noncomputable def c540tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c0c30f0c0cf0
noncomputable def c540tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c1c0340c13330fccc0070c1
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c540tll c540tlr
noncomputable def c540trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c0b3023c08fcd33343cdcf34c02
noncomputable def c540trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fcf3f30c3c0f30ccf3333ccf0f3
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tll.values = true := by
  decide +kernel
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tlr.values = true := by
  decide +kernel
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540trl.values = true := by
  decide +kernel
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540trr.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 8384715257
noncomputable def c541tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc030f0cccc0f330cfcc03c30cf0c0f030000c33030030c0fc30
noncomputable def c541tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff00c030f3f00ffc33ff03f3c033f03c3c03cf0cf3c333f0
noncomputable def c541tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c541tlll c541tllr
noncomputable def c541tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc3000730cccf33333ccccc303f0c0f0333c0c0cc333f0c
noncomputable def c541tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d33c34cfc130034cc0d30304ccc130c04cf0100304c3c1
noncomputable def c541tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c541tlrl c541tlrr
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c541tll c541tlr
noncomputable def c541trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd03f3403cd30f3433cd333343ccd3033430cdcc3373ccd
noncomputable def c541trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f02cfc0803020cc0b3302cc0083c020ff373fcd0c00b3c02
noncomputable def c541trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c541trll c541trlr
noncomputable def c541trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333cccc3330cccf33330f0cf3c330c0cf3033330cc0333
noncomputable def c541trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f33c3ccff300c3cc30f033ccccf3cfccc00f3303ccc3f3
noncomputable def c541trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c541trrl c541trrr
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c541t⟩
theorem c541tlll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlll.values = true := by
  decide +kernel
theorem c541tllr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tllr.values = true := by
  decide +kernel
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c541tlll c541tllr (by decide +kernel) c541tlll_closed c541tllr_closed
theorem c541tlrl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlrl.values = true := by
  decide +kernel
theorem c541tlrr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlrr.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c541tlrl c541tlrr (by decide +kernel) c541tlrl_closed c541tlrr_closed
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trll.values = true := by
  decide +kernel
theorem c541trlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trlr.values = true := by
  decide +kernel
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c541trll c541trlr (by decide +kernel) c541trll_closed c541trlr_closed
theorem c541trrl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trrl.values = true := by
  decide +kernel
theorem c541trrr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trrr.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c541trrl c541trrr (by decide +kernel) c541trrl_closed c541trrr_closed
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 9664715257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x118c6c940006e31b250000000c8040678e36de033d4000080400046d891900136dc6360004c6318d80013b8c6360067800050c00000000601ec7800018033ea000e36000ac6db8d8
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc38db0fc00346d87cb00016ddaa6ccf60000793000c000de4c0678076ab3000118d920c0005b12302019e00118a80005b71b55000d1b6ecf40678071b5500000190c080006e36483
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890668858173) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46db8db038dadb8ee318c6201c40018000), (unpackWindows 4 3 5 0x19e67b00030000), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890668858173) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 10944715257
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700dcc340cd03070c13f33001cc073c1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc302cc08f02000b0020f373cd3f34c02
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c3f3cfcc30f3ccc0f330cc333cccf0f3
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 21184715257
noncomputable def c544tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf00f3c33cf03ccc0ff30000c330303c0c0f0f0
noncomputable def c544tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c0cc33330c0fc30300c3cfc03ff03ffc3300c
noncomputable def c544tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c544tlll c544tllr
noncomputable def c544tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303073fcc3000400c10cf3333cccc3303ccccf3303fcc
noncomputable def c544tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd33c34c0cd0c334c00d00f04c3c133f04c30d
noncomputable def c544tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c544tlrl c544tlrr
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c544tll c544tlr
noncomputable def c544trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff340fcd33f343fcd30f3433cd0f3373ccd00f3733cd
noncomputable def c544trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330fc0b3f02300cf3302cc00803020cc080f02
noncomputable def c544trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c544trll c544trlr
noncomputable def c544trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f30fccf3f33003cf33330f0cf3c330cccc0f33
noncomputable def c544trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc0ff3333cc03f330fcccff3
noncomputable def c544trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c544trrl c544trrr
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c544t⟩
theorem c544tlll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlll.values = true := by
  decide +kernel
theorem c544tllr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tllr.values = true := by
  decide +kernel
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c544tlll c544tllr (by decide +kernel) c544tlll_closed c544tllr_closed
theorem c544tlrl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlrl.values = true := by
  decide +kernel
theorem c544tlrr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlrr.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c544tlrl c544tlrr (by decide +kernel) c544tlrl_closed c544tlrr_closed
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trll.values = true := by
  decide +kernel
theorem c544trlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trlr.values = true := by
  decide +kernel
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c544trll c544trlr (by decide +kernel) c544trll_closed c544trlr_closed
theorem c544trrl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trrl.values = true := by
  decide +kernel
theorem c544trrr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trrr.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c544trrl c544trrr (by decide +kernel) c544trrl_closed c544trrr_closed
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 23744715257
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333700dcc340cd03070c13f33001cc073c1
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c545tll c545tlr
noncomputable def c545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303330cc0c2c308cc20c0b302cf34fcd3008f02
noncomputable def c545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fc3cc3f3ccccf3303cf3f3
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trl.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trr.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 714339257
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c130f40fdc007c0100c0c3030300c1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 746339257
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c130f40fdc007c0100c0c3030300c1
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf02f008302cc08c3e
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 707947257
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30c0cc330ccc03c03f000c303030c300c
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0f073c100f70c100070010304cc1
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038302cc08f02000b002c3f43fdcff4c02
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc033cc38cce3f3b033
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 711147257
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0fdc3040fdc00403030c0c0c0304c02
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 714347257
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f700100c0c3030300c1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 717547257
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0fdc3040fdc00403030c0c0c0304c02
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 723947257
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f700103070c1c030c0c00c0c300030001
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 727147257
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f700100c0c3030300c1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 730347257
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002c0040c100c0c3030330c1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 739947257
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd303300100c0c30f0c00c1
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f33c0bf02f008302cc08c3e
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 743147257
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30700100c0c303033c01
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c3e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 746347257
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3040fdc3f700100c0c3030300c1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 749547257
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd303300100c0c30f0c00c1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3ec0cfc333c0bf02f008302cc08c3e
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 755947257
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c3040cc00c0c3030330cc
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cf302c3f4c020c08f02
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 759147257
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230fb0fdc3040fdc00403030c0c0c0304c02
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4544755257
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f700100c0c3030300c1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3c3cc0330c0b3023c0b033
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17344755257
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3040fdc3f700100c0c3030300c1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3cff020c0b3023c0b033
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 704771257
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f043fcc0c33033cc300040ff00ffc030f0000c330300cfc0300c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff303c08c033003cccffd0c008c3fd303f403fd03ff40302
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 733579257
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0f073c13f070c1c0073010304cc1
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc083fd03f70fd33f73fd
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fccc33cc38033c0cf333
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 765579257
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x34d00000805d3a000020100323edb5f019c8fb6d7cce723edb5f32e98003a74067205b35f0069800040c000000006026e98000180cba600028b339c816cd7c
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6430201a60011c8b2e9800b651067401f616739d007d859cba601f6ce4d370003ecd74e8000163739d000b83101a601f6ce5d370003ecd
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339c8fb076a34dc000264f39c817076a00323ec1da819c8fb076ace5c3edbf3b2e98004752ce5c05b3f380030fb6fce065c3edbf3819c817076a
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x197007d9c3ce5c01f670c19cf6dfcbbce73db7f2ef397000b9c30672b67f2ef39cad9fcbb000c000e64c00076dfc9b0032b67f2ec00cf6dfcbb
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007628777875) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 109254725582) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3e8fb602d8002c0018000), (unpackWindows 11 3 5 0x19ce419c8019cba6034f397032e74dc69b80030000), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007628777875) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 109254725582) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1984787257
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb002c3040fdc3f4001c00400c00c0c3030300c1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0cc0f3c3cf3c23f08f020c0b3020f08033
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 3264787257
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300830200080fdc3f7002c3070010304c0c00c0c30000403d
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0f3c0cc0f3003f3c23f0b0c23c080c20f08033
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 5824787257
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc080fdc3f4c02c0040c100c0c3030330c1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0f3003c0cf00cf0330f0b3c23f080f3
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 8384787257
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30300ccc0303330000c3303000cc33330
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f4c0fd033f40cc13000400c130304ccc1
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c569tll c569tlr
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333cccf3303cc0cf30033cc0330cf0b33c2ccc0b300200c08330200f0800f3
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 10944787257
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080fdc3f4c02c0040c100c0c3030330c1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033cfc23c083c2cf0b033
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 14784787257
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080fdc3f4c02c0040c100c0c3030330c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcfc23c083c2cf0b033
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 21184787257
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ffc0300c0c33033f0000c330300c3c00ff0
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff403fd30ff4c03d3000400c103f04c0fd
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0fc20ff0830c20c008030203c0833c2
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff00fcc0ff3300fc03ff
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 23744787257
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080fdc3f4c02c0040c100c0c3030330c1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcfc23c083c2cf0b033
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 25024787257
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3330010307c0c00c0c303030ccc
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bc0203f70fd3008302
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccfc2f3083c2cf0bfc2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcff3f3cc3f3cfcfff3
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 704795257
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd300b03d03070c103f4cccf330c0c00c0c30f033001
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03303ccf020c0b302fc0b0f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 704651277
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303cf302c0083023c0b0cdc3040cd303003030c000c0304002
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 704659277
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c1003400100c0c3030300c1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf302000b0020c08f02
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 707867277
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0800ec3370c10334c0c00c0c300307002
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 711067277
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033400100c0c3030300c1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc0800e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 714267277
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302003800203370cd030403030c0c0cc307002
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 717467277
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0800ec3370c10334c0c00c0c300307002
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 723867277
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033700c13030400cd0c033300c000c300300c0c000c1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cf0033003cf00f30cc0b330200c0b030230c08000e
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 727067277
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0800e
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 730267277
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302003800203370cd030403030c0c0cc307002
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 733467277
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ecc08f0200cf00203370cd030403030c0c0cc304302
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 739867277
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0803ec3370c10334c0c00c0c300307002
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 743067277
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3030300c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc03e0c0b3023c0b03e
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 746267277
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340c100c0c3030330c1
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c08033
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 749467277
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c0c00c0c30f0c00c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300ccc3303cc03e0c0b3023c0b03e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 755867277
noncomputable def c590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2709837b7a89c26006dea0069d71b7a801a60dedea0000571fb9800000000601464800018001a60001430069801b7a8
noncomputable def c590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a78db5550069836d5549c260db5550069800d5549c278dedea0069ef7b7a89c27bdedea2709800d554
noncomputable def c590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28424255400) c590tlll c590tllr
noncomputable def c590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd386f6daf034e00db6bc0003636daf0000dbdb6bc26a3000daf001a7bdb5552709ef6d55401a75c7d570003036daf0
noncomputable def c590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8dbf934003036fe4d34e00dbf9366a30003e2500018fdc804d3501b5c190001b6d7064069edb5c41
noncomputable def c590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c590tlrl c590tlrr
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682713986388) c590tll c590tlr
noncomputable def c590trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21350000db651b80001a38069b6b882a34d400036d80007ee430234e1bdbf934d35000030200000190c0800036b8302
noncomputable def c590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x34d5bdef6d8d35637bdb684d58def6d8d35037bdb684d4006f6d8d35571bdb684d55c6f6da135037bdb6
noncomputable def c590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907580390838) c590trll c590trlr
noncomputable def c590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x270e6f7b6be01b98dedafa70e637b6be01b9bdedaf806e037b6be01b8006dafa70e001b6be01b95c6dafa70e037b6be
noncomputable def c590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x34e1b6d678cd3801b59e3000db6d678c00363f799334d4dae37fa6a30000483000c000e64c00301b59e3
noncomputable def c590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 862687182) c590trrl c590trrr
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282086710710) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 922156621) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xae3fbdef1bd837bae36006db5c63f7db6a06d77b6e36d06da00340018000), (unpackWindows 7 3 5 0x1384c0699a7034d535180030000), c590t⟩
theorem c590tlll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlll.values = true := by
  decide +kernel
theorem c590tllr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tllr.values = true := by
  decide +kernel
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28424255400) c590tlll c590tllr (by decide +kernel) c590tlll_closed c590tllr_closed
theorem c590tlrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrl.values = true := by
  decide +kernel
theorem c590tlrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrr.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c590tlrl c590tlrr (by decide +kernel) c590tlrl_closed c590tlrr_closed
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682713986388) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trll.values = true := by
  decide +kernel
theorem c590trlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trlr.values = true := by
  decide +kernel
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907580390838) c590trll c590trlr (by decide +kernel) c590trll_closed c590trlr_closed
theorem c590trrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrl.values = true := by
  decide +kernel
theorem c590trrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrr.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 862687182) c590trrl c590trrr (by decide +kernel) c590trrl_closed c590trrr_closed
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282086710710) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 922156621) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 759067277
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0803ec3370c10334c0c00c0c300307002
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 765467277
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0803ec3370c10334c0c00c0c300307002
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1984675277
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 3264675277
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033400100c0c3030300c1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3ccf02c008302cc08033
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 4544675277
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3ccf020c0b30200cc00203370cd030403030c0c0cc307002
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 5824675277
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 8384675277
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033700c13030400cd0c033300c000c300300c0c000c1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00f3c03ccc0f30cc0b330200c0b030230c0b0033
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 9664675277
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0c103370cd000700100c0c3030300c1
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3ccf023008302cc08033
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 10944675277
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3ccf020c0b30200cc00203370cd030403030c0c0cc307002
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 12224675277
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3cc033cc08f02c0cf00203370cd030403030c0c0cc304302
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 14784675277
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 17344675277
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340c100c0c3030330c1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cc0330c0b3023c0b033
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 18624675277
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c0c00c0c30f0c00c1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300fc0330c0b3023c08c33
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 22464675277
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 23744675277
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340c100c0c3030330c1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cf0c2cc08f020308033
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 25024675277
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cf0f33c08302cc08033c3370c10334c0c00c0c300307002
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 707891277
noncomputable def c607tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a00de653381952800de6461054a003799186952800de6460019500000a0c0000000000c00a1890000030054a3000000c01541500000a0c
noncomputable def c607tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1950de64e2954a3000035de000000000c40154a180003789556950de64a4c01a8037994ce156a00de6533801a543799293154150000ca5c
noncomputable def c607tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373971625595704) c607tlll c607tllr
noncomputable def c607tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x67994dc811952800d770c5054a0035dc316952800d770c5054a0000dc3101a54379938a556950de64e2919528000370c5a54a0000dc31
noncomputable def c607tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x31060269569e6537204654a000006024152800001808655a7994dc8141541e6537205a5507994dc8100069e6537205055a7994dc81
noncomputable def c607tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111396311587969) c607tlrl c607tlrr
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373924380954153) c607tll c607tlr
noncomputable def c607trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x156950d77102a0065435dc40a954150d77102a01a5435dc40a806950037102a0000194dc686801950037102a5505400dc40a956950037102a
noncomputable def c607trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x655a7993a05641541e64e8159a5507993a05600069e64e815800067993a0565505594dc6908069565371a4255a5594dc690865507993a056
noncomputable def c607trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1741159864898) c607trll c607trlr
noncomputable def c607trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x60000d51301a5594dc69a9569565371a6a54a180000240c019565371a6a69569e64e8159a54a00378c660000194dc69a9541565371a6a
noncomputable def c607trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a5500035d57369569e65355cc65500035d5734154000d755cc655a7994d57341540000355cda5500000d57300069e65355cd055a7994d573
noncomputable def c607trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111394271843699) c607trrl c607trrr
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287361121624150) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287290362432526) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x37837990035de6530000c0000), (unpackWindows 17 3 6 0x1a55a41568655a00069569501a55541500655a55041540655069529054a195295286000180000), c607t⟩
theorem c607tlll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlll.values = true := by
  decide +kernel
theorem c607tllr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tllr.values = true := by
  decide +kernel
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373971625595704) c607tlll c607tllr (by decide +kernel) c607tlll_closed c607tllr_closed
theorem c607tlrl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlrl.values = true := by
  decide +kernel
theorem c607tlrr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlrr.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111396311587969) c607tlrl c607tlrr (by decide +kernel) c607tlrl_closed c607tlrr_closed
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373924380954153) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trll.values = true := by
  decide +kernel
theorem c607trlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trlr.values = true := by
  decide +kernel
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1741159864898) c607trll c607trlr (by decide +kernel) c607trll_closed c607trlr_closed
theorem c607trrl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trrl.values = true := by
  decide +kernel
theorem c607trrr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trrr.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111394271843699) c607trrl c607trrr (by decide +kernel) c607trrl_closed c607trrr_closed
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287361121624150) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287290362432526) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 743091277
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc000e24c0035a6eae68a8c000120c0035a6ccc634540000c080000064302000d69bab5806c8ed37318a8c000ec940688ed3629345401da660000000018051920000600068800050c0000000c80406a8ed3739
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b4c0018000), (unpackWindows 5 3 5 0xd1345515180030000), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 711099277
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c043ff0cffc0300ccc3c033f0000c030300c3c333f0
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3400cdc033403cd0fc0400c103c070f0133c0700c1
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030230c08cc020f0080302300080c0203f370fcd33f370c02
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0f3333ccc00f3c0cccc333c303b003300ccc0f33
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 714299277
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c07030130c043fcc0c33033cc00c073ff0ccfc03ff0cc3c000300c0c030f00cfc0300c
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300b000230008cfcd03f370fcd0000b03cdc033403cdc0304cf010fc0400c100334c3cd
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200449) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f38c0ce00f3800ce0303b0c0ec033b000e03c08000ec0c08cc020f008030230c08c00e
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3c03cc03f333ccc0f33c3ccc00f3c0ccf003300ccccfce03f3b0fce000ccc333
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200449) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 717499277
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c043ff0cffc0300ccc3c033f0000c030300c3c333f0
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3400cdc033403cd0fc0400c103c070f0133c0700c1
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030230c08cc020f0080302300080c0203f370fcd33f370c02
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0f3333ccc00f3c0cccc333c303b003300ccc0f33
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 723899277
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ec78e318e07b1e000e381ec780718e0559e01c6380000629a998000000006014648000180019e0001430067e29a54c
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf60071c3d7a8c000f0940678e38a31019f18e28c400053532017b1f18c6381567c6318e00000000c804cf50078a19
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470906964192) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67c71462a00000190c080006a64302019e3c518a8cf54638a597aac38c70f4cf64631c3d7aad18c70f4cf50000302
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eab46387d333d838e1f4deab0e387d333d918e1f4c003535379333d51c52da9ea30000483000c000de4ccf600787d3
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879840574) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890683726909) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18a6a31c0e3800f11c529a9c6311c6201c40018000), (unpackWindows 7 3 5 0xf55806799ec33d4f5180030000), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470906964192) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879840574) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890683726909) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 727099277
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19f6956360067c6318d8019f58c6360067cab18d87b1e000e36006780718d8000000006014648000180019e00014300678e318d8
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf60071b3d00016962465ea30003b25019e38da4c400056369190000000c804cf50076919000118da4640004ab6919
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27857332960) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b1230200000190c0800046d230200015b48c080035a55b3d000d18c6cf40035631b3d000d2ac6cf4cf50000302
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35a587cb000d18d9f2c00356367cb000d2ad9f2ccf600767cb000d1b4b0f9ea30000483000c000de4c0030e367cb
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27798611498) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820190013) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1696255b56368c6c38d803b5a558da52ac6b18c6311c6201c40018000), (unpackWindows 6 3 5 0x6799ec33d4f5180030000), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27857332960) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27798611498) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820190013) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
