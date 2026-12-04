import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c578M : Machine 4 := unpackMachine4 21633837287
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf300c0cf0300c00003c00fc00cc0
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340310330cccf330331
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c8ff2ffc80f2fc34c323cc8cf2
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffc3f0cff03fcccf0f300fcc3f
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 20481837327
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c803f0cc4c0d30c8c0cf0300c00003c000030031
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 20481837347
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d30c8cf2f0300310003c000300331
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 20510637367
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00fcc0d30c8cf2f0300310003c000300331
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 20517037367
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e00fcc0d30c8cf2f0300310003c000300331
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 20520237367
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd58a8fc746b562a3f1d00548054d3c015203534f00029a8fc5c00002a3c402eb98000308000000004000548000100ec520000402eb98000318
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x69a8f5e1035a6a3d7840068a8f5e1035a2a3d785ad68a8f5e12dd6001a935abe80028d100014788a040028002a255f62000a895abe80068d1
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29a9aba6001b47e1ab800051f86965f6200012680028a9aba65f6200012280028a8f48a016e01517a405b80d45e9000a00012280029a8f48a
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6afa0151f1cb7580069d200000151e5c05b80d47af03560353af9ad580d4ebe6b5b47e1ab80d58054ebe6b560153af8b7580029d2
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57665357486) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844313650657) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x35002a1a8f151e00180010000), (unpackWindows 11 3 5 0xd5f405bafb16b5a06b400696eb6b5606ac0028000), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57665357486) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844313650657) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 20539437367
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43313c33f0c3333cc03033f000003c000303c0c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe00fc03e30f833e03c8cf23c34c323cc83f2
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 20542637367
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33fc0f033f0c0303cc00003c00fc003c0
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcff230f8f3e30c8f320cc4c0d3c34cf2
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 20993837387
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc00c7cc0f033f0c3c03f000000c00f0000c0
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fccf2000c30300c8c320034c0d3c34f32
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 21633837387
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0c3c33f0c0303cc00003c00fc00c0c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccf20ccc03f30c8f320cc4c0d3c340f2
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 20481837427
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c000303c3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc320cc4c0df034cf2
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 20481837447
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0003000fc
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc323037c0d30c8cf2
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 20485037467
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c4cfcf3f00310303c3c0003000f0000fc
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e00fcc3ff0c8cf23037c0d30c8c0e
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 20488237467
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe46b853f1c13b98acf360016b853f1c39148056dbce452fc2b6f00548056dbc4ee7853cd82bc89acdaa44ee60000c200029acdaa40001853c400000000010001520000403914800010000002b3c400054bf0adbc
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d9f8555000aa7e1556bc8a9f85552a77679ad34a9da9e6b4d8a76a79ad3629dd9e6b4d2a76001ad340028002b25af22000ac9400029e2281e46a2b3f1c0000000228100016788a0629d8006b4d
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24304745584) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a7767e26aa29da9f89aa2a7767e26aabc88acf49aaf22000126abc8e14f49a2a76a7e26a8002e14f48a8d79679a364002800048a8d78a79a364b5e00068d98d78001a364b5e29e68d92d79679a3640028acf48a
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3914bcd66efe4520359bbc054bcd66ef8d780159f1e35e3f0a7c72d780159f1c05480d66ef00000159e5e29d80029da0000fc29e5f91abcd6e36e46a035b8d805abcd6e362a76000a768b5e3f0a7c7
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294288950) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3008853149013) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x59f853f0f35806b0056159f853df8559e653cc00180010000), (unpackWindows 11 3 5 0x11af0b5e453b2a77c8d405ad791e45202a40028000), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24304745584) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294288950) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3008853149013) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 20501037467
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40fc33f3cfc00f0c3c0003c000303c3c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e00fcc3ff0c8cf23037c0d30c8c0e
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 20504237467
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a72001a91400051e2281000a000a89400000022814e620352da1398d2d4b680000a788a04054d34acbc000a6a36690002da8d9a400002a3c400000000010001520000400000694f1004e620000c200548054cbc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54d2d46e700000151e5c05480d46e72a72000a34805980d4d3601674b534d8000534a7972a726a6a2a8002e94f48a000a2a3d228002da9a54d2a736a5a9140029a9a54d000a0001228a9cda9a8aa
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729232796229) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a9a35356a58d4b52d401a80150547e94fa69400180010000), (unpackWindows 4 3 5 0x2a7202a40028000), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729232796229) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 20510637467
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30fccf2f034c32f0c8c0e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 20517037467
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f803f30fccf2f034c32f0c8c3e
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 20520237467
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cfc00c7c31f0f00fc0003c000300cfc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f803f30fccf2f034c32f0c8c3e
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 20523437467
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f803f30fccf2f034c32f0c8c3e
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 20533037467
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f803f30fccf2f034c32f0c8c3e
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 20536237467
noncomputable def c599tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6a366923788000318000bb5366900000a8f1000000000040005480001000001b53c4013988000308
noncomputable def c599tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a726a36712f1b9a8d9c4cc6e6a3671331bed4d9c401534dab2f00548054cbcbc6fb536710a9ced4d9c4
noncomputable def c599tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22728322236) c599tlll c599tllr
noncomputable def c599tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14788a0400000022810000a788a0637880d4bec4e62adaafb2378d36abec4e634daafb139880d4bec
noncomputable def c599tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6a6d53731bed5b54d2a73b56d534002ed5b54dbc6e001a91731b8006a452a72001a916f1bed5b54d
noncomputable def c599tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099429) c599tlrl c599tlrr
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437573684204) c599tll c599tlr
noncomputable def c599trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a73b56e2aaf1bed5b8aacc6fb56e2a8002ed4f48acc6e6a6d534a9c9a9b54d000a00012280028a8f48a
noncomputable def c599trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e674dab6d8059d36adb68de74dab6da379ab6adb6cc6e6a6e2a8a9c9a9b8aa0166adab6d9399ab6adb6
noncomputable def c599trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237225281706) c599trll c599trlr
noncomputable def c599trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x151e5c0002b6a79700014da9e5ef1b80068d28de603536d939980d4db62a72000a34b31b80068d2
noncomputable def c599trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520351b9c054ab6a6e701534da9b9e37880d46df4e62ada9b7e378d36a6df4e634da9b7d39880d46df
noncomputable def c599trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437573682911) c599trrl c599trrr
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025845174) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237225280845) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x6a6f6ad80d400a82a3f6a7d36a56d400180010000), (unpackWindows 8 3 5 0x2a7398def1ba7318de202a40028000), c599t⟩
theorem c599tlll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlll.values = true := by
  decide +kernel
theorem c599tllr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tllr.values = true := by
  decide +kernel
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22728322236) c599tlll c599tllr (by decide +kernel) c599tlll_closed c599tllr_closed
theorem c599tlrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrl.values = true := by
  decide +kernel
theorem c599tlrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrr.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099429) c599tlrl c599tlrr (by decide +kernel) c599tlrl_closed c599tlrr_closed
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437573684204) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trll.values = true := by
  decide +kernel
theorem c599trlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trlr.values = true := by
  decide +kernel
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237225281706) c599trll c599trlr (by decide +kernel) c599trll_closed c599trlr_closed
theorem c599trrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrl.values = true := by
  decide +kernel
theorem c599trrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrr.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437573682911) c599trrl c599trrr (by decide +kernel) c599trrl_closed c599trrr_closed
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025845174) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237225280845) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 20539437467
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034c320cc7ffc00c4c0df3f00fc33f00c00003c00f0f0ffc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffff83fe3ff803f33fbc3e03f8ff233c83f230fbcfe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 20542637467
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f03c00003c000303c3c
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc0d30c83313ff3ffc00c4c0d
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c601tll c601tlr
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3ffbffe33f8ff230fbc3ef3f8c3f
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 20609837487
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16988a057da00004890156015bb30abe8ad3d5000000008a0400069d98940001a77dad0055800010000000000402893800010000002b4c40000069df6c4
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8cf4efe7001b3d3bffd7da00569a7000b3d3b2bcabe8002a5b000a00016280028ad358a000a000acb4055da7a775ed120000e080000056997
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4072836967197) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2d3d005615a73d380010000), (unpackWindows 6 3 5 0xabeafb40157da240028000), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4072836967197) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 20673837487
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3c00ff0030c0c8300df00c830f200cc4f03c000c4f00000003300000303c00d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 21249837487
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0003000fc
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc03f30ffc323037c0d30c8cf2
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 21313837487
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccf2f034c32f0cbc33
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 21569837487
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff03c3cfcf00c00003c00fc03cc0
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c34031f3f0ffcfff0331
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3333c8ff2f0ccc32f334fcdff34f32
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3fffcc03f30fc33f
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 20481837527
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f03c00003c000303c3c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf23fc8c0dfff00310cc4c32
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 20481837547
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7c3cfcf00c00003c00fc03cc0
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf200fcc323034f0d3334f32
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 20485037567
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333803f3034c3233cbc3c00c40c00003c00c0f0331
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 20501037567
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfc000c00003c000c03cc0
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf20338cce30c8f320cc4c0d3c340f2
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 20510637567
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7c3cfcf00c00003c00fc03cc0
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce00fcf323034f0d30c8cf2
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 20517037567
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fcc0d30c8cf2f0f00310003c000300331
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 20520237567
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c0d03f0cfc00c7cc0f0f3f000003c000303f3c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc33f33f83fe00fcf3233c8ccd3c37f0d30c83f2
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 20523437567
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034c3200c433130340fc33f00c00003c00f0f3cfc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff803f33fbcfe33c83f2f0f83fe
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 20526637567
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c0d3ff3ffc00c4cfcf3f00c00003c00f0f03fc
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fe3ff8ff233c83f233f803f
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 20533037567
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc0f03c3c0003c000300cfc
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfe0ff8ffe33c83f20cc4c0d30c8ff2
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 20539437567
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f0ffcfff3c3c0003c000300cfc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f83fe3ff83f23034c3233c8ff2
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 20542637567
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cfcfff03c00003c000303c3c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe00fcff23034c3233c8cfe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 20993837587
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc43fcfff3f3cff03c3cf3f3cc00300cc03c000003003c00fc00fc0
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff00fccff000ccf23fc83c30cc803230c830d0034c0d3c34f32
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 21249837587
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc43fcfcf3cfcfff3cc0ff03f000003c000303c3c
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fcc03f0cfcf3233c8fcd3c34ccd30c8ff2
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 21633837587
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc0f03c3c0003c000300cfc
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc03f33fc3ff0fc8ff23034c3233c83f3
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 21893037207
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc0303000fcf0320033430320c038300d0c0c400f1fc000000030000f000000c4f00d
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 22021037207
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0343031003c7f00000000c0003c0000031
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00c3000fc300e0033430323c0c80303
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 22149037207
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c430310f0c7f0c03cc03f300000c7fc0033000fc00fc000000030000f00003000c300
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc003f0c0fc3c0e3ccc8300e00c0c3c320c0c8f0323cc34f00d0f034fc0d00334fc32
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 22213037207
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3003f003fc0030c03f00000000c0003c000cc00
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0343c31003c430313c303f0c0000c40c31
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258816) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc320c0c8f0320f0c8f30d0f034fc0d0cc3400cd
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030fc03033ccc8300e0f038003f
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258816) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 22277037207
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c003c003f003fc003c003f00000000c0000c000cc00
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0f0c400f10003400313cc03f300fc3003031
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc32000c830323c0c8f30d030343c0d3f03400cd
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f00c0c003f0c0fc3c0e3f0c8f3320c0380003
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 22341037207
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c00fc00ff003f00000000c0003c000cc00
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f10c0343031fcc03f0c0000c43c31
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62208) c627tll c627tlr
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fc003f0c0fc0c030f038000300c0cf3320f0c8fc320c0c8fc0d3cc3400cd3c0c8300e
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62208) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 22469037207
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c003c003f003fc003c003f00000000c0000c000cc00
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c0c43c31003c7f0c03cc03f3000c3000031
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c800cd0c0c8f0323f034030d3c0340c0d0f034f30d
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f00ccc003f0c0fc00333ccc8300e0f0380c33
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 22981037207
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d0c0c400f10c037f00000000c0003c0000031
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00fcc0ff3000fc03330c0c8f0320c0380cf3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 21768237207
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c430f1cc3c4f0f1300c7c03100000f000000c400f1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc038003f300fc300ecc0343032cc0c8f00e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 21899437207
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0034300dfc3c730f13c3c4c00d003c4c031f00c4f000000033000000c430f1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03ffc00f30033c00c003ffc038300e3c0383032300cbc032cc0c83003
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 21963437207
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f300c830320c03800f130034f000000033000000c4300d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 22027437207
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f1003c700f1303c400310000330003c0030031
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8300dcc034c00dcc3c4f0f1fc3c7c00d
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c0003c000cf00e0c0c8300ecc03bf00e
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff003f300fff0030c00f30033c00c003f
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 22219437207
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003f0c038c0320c0c800033003400f100034f000000033000000c4300d
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 22283437207
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003400f100034f000000003000cc0000031
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00030c00c000e000c8c0320c0c8300e
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 22347437207
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f300c830320c03800f130034f000000033000000c4300d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 22475437207
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f300c830320c03800f130034f000000033000000c4300d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 22667437207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc003f0c0cc30320c038f0330c03400f130034f000000033000000c4c032
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 22987437207
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800048a2d240019cd405a000673594a40019cd4000462b281000a0009c9692900067350000272ca06926800031800000008a04b468000308000000004000548000100949a0000c600003a2b281
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a19d1946a4a46746518b4919d19460168033a51a92900ce9462d24033a51a52919d19462d240019aea52900066baa4a40019ae8002c631a2e000a67468b8002ba31a2e01680009aea52900ce946
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671410734) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a00ce8cba4a4033a32cb4900ce8cb000118c565c00019d15970000e8c565e52900ce8cb016918c651a92946319462d2518c651805a3a31946a4a4e8c6518b493a3194694a518c6518000004e597
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c6318d3000a674634c002ba318d3016918c632e92946318cb2d2518c632c00280ce8d30168e8c632e9293a318cb2d24e8c632c05a19d18cba4a4674632cb4919d18cb94a4e8c632e52946318cb
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553653565643) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553687513414) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62e8c4ce880ce009c00180010000), (unpackWindows 6 3 5 0x5a1692a4a529480028000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671410734) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553653565643) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553687513414) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 21838637207
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c400f10c3c730f1000c4c0310000300003c003c031
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc003f000c003f0c038f00ecc0343032cc0cbf00e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 21902637207
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1f03c430f1cc3c400f1c03c4003100000f000c00c4c0f1
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03ff000c003fc00fcf00efc038300ecc0343032cc038c003
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 21966637207
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc034000dc0034f0f10c3c730f1fc3c4c0f1003c700f1000c400000c000f000c00c7c0f1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03fc00fcc03ff000f00033000c003ffc03b300e3c0383032000cb00320c0380003
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 22158637207
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c03f30c8c0e000c0f10037c000000c0000c4c0d
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 22222637207
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c03cc03f3003c300fc0000000f000fc003fc00
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f034f00d0f03400f10c0c40c310f0c4300d
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e3f0c833323ccc8f0323cc3400cd0c0c83c32
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030fcc3033000ccc0300c0c003f
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 22478637207
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0c0c8300e300cc00f130034f000000033000000c4300d
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 22542637207
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a8a4d7d9abea2935f6405c0a4db45c452000a474002800292dabf02936d140000a4d2812e220001224055800010000000000402293800010000000008a05f888000489
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d5f26dab8df57c9b6ae30170000a32eafc00028cb000b26dab8c00000526972e220149a9cb578052c36000a00016280028052c367d5e014b0d9f8880526a7
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3372757287810) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa429340010000), (unpackWindows 11 3 5 0x157e005c55f5016afc44b88beaf2d5f88a40028000), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3372757287810) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 22606637207
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034f0f1fc3c4300d003c430f100000f000000c730f1
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ff00cc003f300fff00ecc0c8300e3c038c033
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 21781037227
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000300f1
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 21781037247
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000300f1
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 21781037327
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000300f1
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 21781037347
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000300f1
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 21781037467
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000f00f1
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 21781037527
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0f0003c0003c000303c3c
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c8ff23038c0d00c433103c4c32
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 21781037547
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230380310003c0000f00f1
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 21781037567
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3100f0c3c3cf3f000003c000c03cc0
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e0338f323034f0d30c80f2
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 21848237207
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303800303c400d0003c0000c4c0d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 21912237207
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303800303c400d0003c0000c4c0d
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21976237207
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c8c3230380f10037c000000c0000c4c0d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 22168237207
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303800303c400d0003c0000c4c0d
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 22232237207
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303800303c400d0003c0000c4c0d
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 22296237207
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f00c8c3230380f10037c000000c0000c4c0d
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 22552237207
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c430f100034003100000f000fc0003031
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f000cc0333000fc300e0033430323c0c8f00e
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 22616237207
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc32303803303c400d0003c0000c4c0d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 21851437207
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 21915437207
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 21979437207
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 22171437207
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 22235437207
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 22555437207
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d3c03400f10c3c4000dfc00000310000030003c0003031
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc003300ccc003f00038300e000c830323c0c8f00e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 22619437207
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00c8c3230380f10037c000000c0000c4c0d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 21790637207
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230380f10003c0000c4c0d
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 21797037207
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230f80f10003c0000c4c0d
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 21800237207
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16200096c4002800261d2c560009875715800261d00000008a0400009892810000000040005380001008ace000040000025c9281
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c569725d157158989745000a9725d14b15a5c97458ae297256e40028989745016226256e62b889895b9016297256e4b158989745
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988560305) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c56e4ba298b15b12e8a65c56c4ba298002b92e8a62c560132299715804c8a62c560000e29715800038a000a0132298002b12e8a6
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b8b92e4af0162c4b92be2b8b12e4af0162e4b92bc058804c4af0000013125c000312e4970000e4b925e2b8804c4af
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586379286694) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089546) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe4b9897004c4b9226240010000), (unpackWindows 6 3 5 0x22b880b15c5658ac0028000), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988560305) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586379286694) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089546) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 21931437207
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc303f0c0f830323c0c803033c03400f10c037f00000000f000000c400cd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 22059437207
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0030c003f0c0f830323c0c803033c03400f10c037f00000000f000000c400cd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 22187437207
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0343c0d003c7f0c0000c4300d3cc00fc00ff003f00000000f00003003f300
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc03030c0f83c3e000fc3c323f0c830323cc3400cd3c0c8f332
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 22251437207
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f034f00d0f03400f1000c40c310c034f0c03cc03f3003f00000003c003f000ff003f0c0
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f0c0fc0c3f00c0c303e0f0f8003f0ccc83c323f0c830323cc3400cd3c0c8f332
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 22315437207
noncomputable def c678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00fc00ff003f0000000030003c0003c00
noncomputable def c678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034300d3c03400f1fcc03f0c0000c4000d
noncomputable def c678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62208) c678tll c678tlr
noncomputable def c678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c8f032030c800323f034f30d003343032
noncomputable def c678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f0c0fc00033ccc8303e0f0f80303
noncomputable def c678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c678trl c678trr
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678tll_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tll.values = true := by
  decide +kernel
theorem c678tlr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tlr.values = true := by
  decide +kernel
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62208) c678tll c678tlr (by decide +kernel) c678tll_closed c678tlr_closed
theorem c678trl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678trl.values = true := by
  decide +kernel
theorem c678trr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678trr.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c678trl c678trr (by decide +kernel) c678trl_closed c678trr_closed
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 22379437207
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf034fc0d0c0340031003c4f00dfcc03fc003cc03f00000000f0003f003f0c0
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f00c0c00030300c003f0c0f8fc323ccc8f0320033430320f0c83c3e
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 22507437207
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3003f003fc000cc03f0000000030003c0003c00
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034300d3c03400f10c303f0c0000c4000d
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258816) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c8f0320f0c800cd3f034030d3cc343032
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f0c0fc0c330c0f83c3e000cc0333
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258816) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 23019437207
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334300d3c034003100000f000fc00000f1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0ff3000fc0cf33c0c8303e00ccc03f3
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 21934637207
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc034f0f1fc3c7c03100000f000000c400f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fff003000fff03e0c0cb30320c0f8f003
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 21998637207
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c003ff00c830320c0f800f1f0034f000000033000000c4300d
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3f00), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 22254637207
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8c3ef00c0f10003c0000c4c0d
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 22510637207
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3003f003fc000cc03f0000000030003c0003c00
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034300d3c03400f10c303f0c0000c4000d
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258816) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f83c320c0f800cd3f034030d3cc343032
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc003f0c0fc03333c0cc0c333f0ccf333
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258816) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
