import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c859M : Machine 4 := unpackMachine4 14119997477
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f30fbc3ef0ffcfd03c4cfdf3f0030f0c0cfcf0c7c02
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 14119997497
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc0230fbc3f33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 14119997537
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0f7c313ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccfe3ffbc02f3f7ffd30f8c3f
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 14119997577
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c4cfdf3f7cfc00c3c3033f3c31
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f0ff8ffefffbc3f
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 14119997597
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc0230fbc3f33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 18343845277
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f000fc0230f8c03000bc3103c4c0c00c000cf033002
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 18343845337
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230fbc03f033c3100c000c30300f1
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 18343845377
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc3e00f8c3ef00fc3103c7c0c00c0c0c30c7c02
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 18343845397
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00c003300c03ff00bc3103c4c0c00c000cf030c3e
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 18343845597
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 18663901217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x61f6c35015201db0d40003df6c3500016c51454000628a2810000fb60a040028ed8a2501520000a040d9e1ef7d803676c3df600d98ed87d0000000006012d980001800366f7bdf600000003281
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6e1f69c3001b6c5270c006bdf69c30000fb41a5c054800669700018a41a5ca96800099b000af7da188002800048e000b6c520a8006db0fb4d001af7bed34006e1efb4d2a4a0000c08002e1f6862
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727594318669) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x76c61f67bec01dad8a5b0fc3def7bc0018000), (unpackWindows 5 3 5 0x152d001a02a40028000), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727594318669) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 18663909217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c30f0c4cf1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcf3e30fbc3e0cfbf3e
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 18663981217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccfefff7c0230f8ffe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 18663989217
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffff83fe3ffbc33f008cfdf3f7c3100c3c3003c4c3e
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 18663997217
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30ffc3ff3fcc3ef3f7c0203c4030f0c3c3133f7c33
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 18983845337
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff30fccc3cf303f0c000c00c0c0cc30f0cc
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0bfc02fcc0800f13f0c4f3313fcc7f002
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccff033ff0cc303eff30bf3c2fff083c3e
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfffff3fc3cffcf3fcfccf03f
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 18983845377
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcf3ef0f833efcfbc0233c7cf1f0c40303333ccc03c4c3e
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 18983845597
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff30f80f1f00bcfc00c0cfcf0c7c33
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 20519845237
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0080f1c3c4c3ef3330cc333300c00c000c0333c31
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 20519909257
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf03f0c0f83002fc00830fe3003400f100fc430cc000c000f03c0c4f00d
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 20519989257
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc3cfe3c0fc303efc00830c20c3f8f03d00fc4c03d3c0c40030033c030cc003c4f33d
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 20519845277
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30f8c3f00fb0f1f00b03ef0c7ccc30c70cc00c00cc33300f1
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 20519853297
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c40f1f333c31c3c70ccf3c00ccc3c0030c0c00f033c0ccc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffcfef0f8cfe00ffc023f37fcd0f34ff1ffc7c0dcf34c3e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 20519877297
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c030f03c3c033f0
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3433cd3cf34f0cd3c0c400f103fc403cd
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c882tll c882tlr
noncomputable def c882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fcc03ff00fc33fe3ff37f0020c0f83ffe
noncomputable def c882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 20519933297
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fff0020c0f8c03f3c0c400f1000c030f00c33003fd
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 20519957297
noncomputable def c884tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc0cf3030cc0ffc0fff03c33033f03cfc0f0f0000c030f000fc00ff0
noncomputable def c884tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff43ffd00ff433fd3cff400f103fc4ffcc03f303fcc3c0c4f0fd
noncomputable def c884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c884tll c884tlr
noncomputable def c884trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff3c3fcc0fffc0fc00fff03fcc03ff00fc33fefc008303e0fff8f03f
noncomputable def c884trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff33fffcfff0fffcf3fffcfffc3ff00ffcc3ff0cffc0fff
noncomputable def c884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c884trl c884trr
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c884t⟩
theorem c884tll_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tll.values = true := by
  decide +kernel
theorem c884tlr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tlr.values = true := by
  decide +kernel
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c884tll c884tlr (by decide +kernel) c884tll_closed c884tlr_closed
theorem c884trl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884trl.values = true := by
  decide +kernel
theorem c884trr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884trr.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c884trl c884trr (by decide +kernel) c884trl_closed c884trr_closed
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 20519845337
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c31fcc4cccfc300ccf333c0c0c3000c00c03303030f0c
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffcf8c3ff0fcc3ef0fbf02f3c7c02f308f3e
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 20519845377
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f1fc330f031000c030cc3c333f031
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3ccfbf33e3c0fc033e0c0f8f03efc0f8333e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 20519853397
noncomputable def c887tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9a00cd5c87a680335720002b64d9242a5ed936491e97b64d924000a0336490a9780cd92400000000600000364d1807a680002261e9780cd924
noncomputable def c887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bd326ca8d405499b2a354bd266ca8d4054c9b2a350000000ca0400049a32817a68d93572005480002814bd20000a052f48006a35
noncomputable def c887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728590767560) c887tll c887tlr
noncomputable def c887trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a5e03352b8002800048e000ad935238a9780cd4ae4bd20045f44a9280003024bd266adf44054c9ab7d14bd326adf45e928000302
noncomputable def c887trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bd326c9afc05499b26bf4bd266c9afc054c9b26bf4bd20019a5c00019b26977a5ed9352b9e9780004c601520019a5c00049b2697
noncomputable def c887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727919678638) c887trl c887trr
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22709712849) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x24d919b26c9a03340030000), (unpackWindows 6 3 5 0x1e97952f4bd202a40028000), c887t⟩
theorem c887tll_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tll.values = true := by
  decide +kernel
theorem c887tlr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tlr.values = true := by
  decide +kernel
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728590767560) c887tll c887tlr (by decide +kernel) c887tll_closed c887tlr_closed
theorem c887trl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trl.values = true := by
  decide +kernel
theorem c887trr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trr.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727919678638) c887trl c887trr (by decide +kernel) c887trl_closed c887trr_closed
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22709712849) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 20519861397
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560000a07135becf8e8469a033edd17a680cfb742e10fb3e3a27843ecf8e8000000006000003ecf180000a033ecb0055becf8e8
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x278419f6d3d2e2767c70b6789d9f1c2d2e1067db4f713c59f19a10001678ca074de8000a99017167c6684002d9f1c2d
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xafb3d638ab280003026f6a0000c08002800058ec234033db64abd00cf6d9c4d667db4f405c3ecf445c4f0fb3d1166bd00cf6d9
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34de80067d7c23467d9edcabd19f67b79af467d9edc05580067975e9a001baf8b89becf5c69e26fb3d71800019f6797
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1212925636286) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22978456893) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19f67d9e033c0030000), (unpackWindows 16 3 5 0xd37b35e8abd611ac4f002e278997135e9a8d3713580ab9e105c200028000), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1212925636286) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22978456893) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 20519893397
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c034fc0d003c4fc313ccc403f10f3303c0c0c3300cf0000c000f00c030f031
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f3c0fc3cfe000fcfc3f0f0fbfcc20c0fbf302fc00bfc02fc30830fe
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 20519901397
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f034f00d0f034000d003c403f10c034fc31000c4f0310c3300030003c00cf00f330f331
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcfc3f00cfc003f0c3f83cfe3c0fc303efc30bfcc2ff0083002fc0083c02fcc083c3e
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 20519909397
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3400f100fc4f00d0f330f031000c00cf00c330f331
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f3f8f03f00cfc3c3efc30bfcc20c0f830fe
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 20519933397
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f1fc3303cccff333fcf0fc033f0f0000c3f030033c030cc
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfc30fe0f3f8f03f3cff7f0023c0f4f33d3c3f4303e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 20519949397
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d003c403f13c0f43ccc000c00cf00c330f031
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfcf03f00cfc30fefc30bfcc20c0f83cfe
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 20519973397
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f3f8f03f0c0f8f33dfc00830fe00fc4f031003c430cc000c00cf00f330f03d
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 20519981397
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd3f3f430fd3c0f4f33d3c3f400f100fc430cc000c00cf03c0c40ff1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f00cfc33fe0c3f83cfe0fff8fffdfc0080ffd0cff4f3fd0fff4303e
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 20519989397
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc033f0c3fbf0020c0f83cfe3c0f400f100fc430cc000c00cf03c0c4f33d
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 20519869437
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0f8c3e30ffccd03c70f13337c02
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 20519877437
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf34f0cd0cf3400f10c3f0f03103fc4fff003fc03ff00cfc00030fc0c0f0f03cfc0f03c
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffcf03f0fffbc03f0c0f83fcd3ff37f0020cff8c0ff
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 20519909437
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcf3efcf8c3f30fbc3e3337ccdf00833e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 20519917437
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f133f3cfcf0c7cf1
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3ef00bf02f334fcdff37cc2
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 20519957437
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30f8c3ff3f40f133f7c02f3f00fc33f0c3c00c3c30f0f3c31
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 20519989437
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7c3c00c3c3030f00fc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fef3f7c0230f8ffe
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 20519997437
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1fff03fc3ff3c3133f3c3c03f03f000c3c3030f3cfc
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff8c3e33fbffd33f7cfdf008c3f
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 20519909457
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0f8c3f00fbc0df008c3e03c4c31f0c4cfc00c00fcf3f0c0d
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 20519917457
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc3ef037c0233f83f1f0c40f133f003003c00fcf3f0c0d
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 20519989457
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe30f7c3103c4cfc00c00fcf3f3c3d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 20519997457
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0fc7c3103c4c3d3ff3cfc0ff00fc00c03f033f3ffc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fccfe3ffbc023ff7ffd30fbc3f
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 20519845477
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230fbc3ef3f3c3100c00fc33f00f1
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 20519845497
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0230f8c3ff3f3c3100c00fc33f00f1
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 20519877537
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3433cd3cf340ff13c0c400f13c33430fc0ffc0fff03cfc000303c3c033f003fc003fc
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3ff3c0fc3ffef00fc303e3ff37f0020cff8c0ff
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 20519909537
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1ffc40f1fff3c31f3c7cfc0ff00fc00c03f033f0ffc
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcffe33fbcfefffbc3e3cfbc02f337fcd30fbf3e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 20519917537
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f003f3cfc
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc343f1fcc40f1f3c7ff1
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c912tll c912tlr
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffffef3f8ffe30fff3ef0f8f3eff0bc02fc0bcc230f8cfe
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 20519957537
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3c0fff03ffc3fc303e0cff8fffd3c3f4f3fdfc0083ffe
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 20519989537
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f003f03fc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcffefff8c3f30f8cfef3f7ffdf00bcfe
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 20519997537
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7cfc0ff00fc00c03f033f0ffc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33f8ffefff7c0230f8c3f
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20519877557
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c0f0f000fc0f3f0
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3433cd3cf34f0cd3c0c400f103fc403cd
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c916tll c916tlr
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00fff00fcf03f0cff8ffcdfc008303e0fff8c0ff
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 20519957557
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff0f3fc03ff003fc000c030fc3c3f033fc
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff433fd3cff4f0fd3c0c400f103fc403fd
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c917tll c917tlr
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff3c0fff03f0cff8fffdfc008303e0fff8f0ff
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 20519853577
noncomputable def c918tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a63b966e9229880cfba4000bb966e9000280cfba4000000006000006e591808a540002a60a9880cfba4
noncomputable def c918tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b546dcb790a9e6e5bac803546dcb790a9e00dbac80354001b6f12d50006dbc8a54036eb222956e5bac8
noncomputable def c918tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377514326948) c918tlll c918tllr
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1532dcb996296ee5955d01526dcb994006ee5955d2a5a033d57629680cf55d2a5bb965575314cb758a94c5200562a53149b758a90000000ca052d54b72de401520000a05314800028100012c8ca0400680cf55d
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57255865828) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a5bb96e4a8006ee5b92a2a5bb96e4a8a9680db92a00012cdda5800680db92a8a5a036e4a8002ee5948e8a4a0000c08002800048e01532dd63c53149b7256d4c532dc95b40549b758f12a4a0000c0800019f7696
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c532dcb2dc0004b72cb701532dcb2dc0549b72cb74c520019e5c0001b72cb74c526dcb2de298ee5b4d68a62036d358a98ee5b4d68a62000135931499f76c601532cddb19314cb376c62a62036d3580548006797
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22710023878) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311173010797) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdcb6036f72ccb7236e4033c0030000), (unpackWindows 9 3 5 0x45312a6314b4a96800d4c5202a40028000), c918t⟩
theorem c918tlll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlll.values = true := by
  decide +kernel
theorem c918tllr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tllr.values = true := by
  decide +kernel
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377514326948) c918tlll c918tllr (by decide +kernel) c918tlll_closed c918tllr_closed
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57255865828) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22710023878) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311173010797) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 20519861577
noncomputable def c919tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030f0cc3c0c0f0000c000f0c03c3c0f0
noncomputable def c919tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c70031f00c7f0fc0c3f330fc3c3f00031
noncomputable def c919tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c919tlll c919tllr
noncomputable def c919tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc433f1ccfc4c3f1c03c403f1c0fc7c3f1
noncomputable def c919tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337f00d00337c00d00037000d30034f00d
noncomputable def c919tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c919tlrl c919tlrr
noncomputable def c919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c919tll c919tlr
noncomputable def c919trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f34f0cdf033430cdcc337f0cd
noncomputable def c919trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fb3002fc00bf3cd0cf3733cd3cf343002
noncomputable def c919trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c919trll c919trlr
noncomputable def c919trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8c3fef0ff803fecc3f8f0fefc3fb03fe
noncomputable def c919trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ffc03f3c0ff003f3cffbf3fe000fcc03f
noncomputable def c919trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c919trrl c919trrr
noncomputable def c919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c919trl c919trr
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c919t⟩
theorem c919tlll_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tlll.values = true := by
  decide +kernel
theorem c919tllr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tllr.values = true := by
  decide +kernel
theorem c919tll_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c919tlll c919tllr (by decide +kernel) c919tlll_closed c919tllr_closed
theorem c919tlrl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tlrl.values = true := by
  decide +kernel
theorem c919tlrr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tlrr.values = true := by
  decide +kernel
theorem c919tlr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c919tlrl c919tlrr (by decide +kernel) c919tlrl_closed c919tlrr_closed
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c919tll c919tlr (by decide +kernel) c919tll_closed c919tlr_closed
theorem c919trll_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trll.values = true := by
  decide +kernel
theorem c919trlr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trlr.values = true := by
  decide +kernel
theorem c919trl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c919trll c919trlr (by decide +kernel) c919trll_closed c919trlr_closed
theorem c919trrl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trrl.values = true := by
  decide +kernel
theorem c919trrr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trrr.values = true := by
  decide +kernel
theorem c919trr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c919trrl c919trrr (by decide +kernel) c919trrl_closed c919trrr_closed
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c919trl c919trr (by decide +kernel) c919trl_closed c919trr_closed
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 20519877577
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc003f0000c030f03c3c033f0
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f3433cd3cf3430cd3c0c400f103fc4f0cd
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f0fff8c03ff00fc03fe3ff37f0020c0f833fe
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 20519901577
noncomputable def c921tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3313c0c40c313f0c43cfc000c000f00c3f00031
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3f034030d3cc34f00d00fc4000d0c0343c0d
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c921tll c921tlr
noncomputable def c921trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303efcc0bf0c2ff30bfc020c00bf0020f0083302
noncomputable def c921trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfc0c3f3f0fc003f0c3f83cfe00ff8f03f
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c921t⟩
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tll.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921trl.values = true := by
  decide +kernel
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921trr.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 20519909577
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc337f0f10c3c4f0f10c334f031fc0c4f0fc000c030fcfc3f000f1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fcf3fe00ff833fefcff8333e3ccfbf03e0c0f8f03e00cfbf33e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 20519933577
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f430fd3c0c400f13c0f430fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f0cff8f3fefcff8f0fefc3f8303efc3f7f0020c3f803fe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 2) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 20519941577
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f13c0f7f03dfc3f0f031000c030fc3c3f3f031
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cffbf3fe3c0fc03fefc3f7f0020c0f833fe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 20519949577
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f400f10c3f4f0fdfc3f0f031000c030fc3c3f3f031
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cffbf3fe3c0fc03fe0c0f8f03efc0f833fe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20519957577
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ffc008303e00ff800f1000c030fc3c0c430fd
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20519981577
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f4f0fd00ff400f1000c030fc3c0c40ff1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f00ff833fe0fffbf00203ff43ffd3fff4303e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 20519989577
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ffc008303e00ff800f1000c030fc3c0c430fd
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 20519861597
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040005de3281d4d6033e3a17a600cf8e801560000a0678400cf8e80156033e3a000280cfbac000000006000003eef1802e10033e3a313580cf8e8
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabd19f19b19af467c66c4b8999f1c2d9e2667c70b57a999f1c2dc4f067c668753c19f19a19af40002a674cd0000a99017067c668400299f1c2d
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3336384285337) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x46aa0000c097aa8000302d4f0033d114abd00cf65d2aca0000c0805599f7d3d0170033d1175358006d3d9e10001b4f71358006d3d5e98001b4f713c00cf445
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26bd00067d7d3340019f5c00019f7797c2340019f5cabd00067d79e26033d7197a980cf5c6000a0001638002beef58e2e26033d7180558006797
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1763755164418) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791347752253) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19f77dde033c0030000), (unpackWindows 18 3 5 0x34cd4d7a2af5846b53c62780170bd4e78997135e99a9af13580ab9e105c200028000), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3336384285337) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1763755164418) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791347752253) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 20519877597
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0cf34f3cd03fc4f031003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc030fc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfff03ffccfff30fffc0ff00fffc3ff3c0fc3ffef00fc303e3ff37f0020cff8c0ff
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 20519893597
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f031003c40ff10ccf03f3c000c003f003fc030fc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0fff8f03f033fc303e3cf34ffcdfc00833fe
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 20519901597
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f13f0c4f3313fcc43cfc000c40ff0000c000f00c3f0f031
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0d3c334330d3cc343f0d030343c0d00034300d3c034fc0d
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf0bffc2ffc0bf0c2ff3083c02ff00830023cf34ffcdfc00bf302
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3f00ffcf03f3f0fcf33f0cff83ffe0f0f830fe0f3f8003f
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 20519909597
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af58006b35abd60042cd400000032817d5ed9b675005480002810001368ca05f57820d9d4000ad9b675000280cd9a400000000600000366d1802d5e0836750b57b66d9d4
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabeb06cdf6405acdb37d9016a66cdf66afa99b37d9016b06cdf66af5cdb3b35abea0019f66af5c1b3b35abd666cecd4054c1b3b35015336cecd6afa80107d9
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22709746485) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f5780008422d5e0335738b57b676aae2d5e085aab9f578216aae7d5ed9daab8002b676aa62d5e035aab8002b66d48e2a4a0000c08002800048e7d5e0002069f5780d6aae
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b36cdafeafacdb36bfabea0041afc05ac1b36bfabeb06cdafc0548006697000066cda5cb57b66d5ce2d5e0835739f57820d5ce7d5ed9b57380004db3697
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792722382) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953542580185) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db3836666cc008366d041a03340030000), (unpackWindows 7 3 5 0x157d405abeaf2d5e02a40028000), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22709746485) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792722382) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953542580185) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 20519933597
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10fff3fffc3c0c7f0fc0cff3f03c000c00ff00c3f3f3fc
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3c3fc03ff3cffc33fe0fffbf0023cff4fffd0c0f8f03f
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 20519949597
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5480002810000000ca06aba820f9ac2a6af9be6b2ababe6f9ac000a0336690002be6f9a400000000600000366d1800000f9b4600a9a820f9ac
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d5737ceaf5355c1f3abd5d5707ceaf5355cdf3abd015337cead53558010abd4d56001aad405499b3ab5015307cead57558010abd
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81408641) c935tll c935tlr
noncomputable def c935trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeaf9bd738a9a820f5ceaaea083d738a9abe6f5ceaaea000206aaba8000842000a0001238002b66d48e000af9b5238a9a80cd5ce
noncomputable def c935trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d5737cdf5d755c1f37d7015337cdf5d355cdf37d75d560041f5c054c1f37d7000066cda5c0004df36974d560041f5d355c1f37d7
noncomputable def c935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682822295) c935trl c935trr
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562434) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137ce0f999b30020f9bc107be6d6cda03340030000), (unpackWindows 7 3 5 0x155d4a9aaeab4d5602a40028000), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81408641) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935trl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935trl.values = true := by
  decide +kernel
theorem c935trr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935trr.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682822295) c935trl c935trr (by decide +kernel) c935trl_closed c935trr_closed
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562434) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 20519973597
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc433fc000c00ff00c3f03ffc
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcf03f00ffc33fe3fff7f0020c0f83ffe
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 20519981597
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd03fc4f0fd0cff4f031000c00ff00c3f000f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3ffe3c0fc303e0fff4fffdfc00833fe
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 20519989597
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0fff8f03f0c0f8fffdfc00833fe3c3f400f103fc430fc000c00ff03c0c4f3fd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 21799853377
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fff0020c0f8003f003c430cd000c0c00c3c0c43002
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
