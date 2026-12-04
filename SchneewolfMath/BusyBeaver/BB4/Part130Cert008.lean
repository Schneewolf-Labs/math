import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c834M : Machine 4 := unpackMachine4 21184755357
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40c100f4c3df030ccc00c3c303033ccc
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f333cfcf30c08c33fcf4cfdf3f7c33
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 707843377
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380f303040303030302
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 711067377
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e00040c100c0c3030300cd
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 711147377
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103f70fd000700100c0c3030300c1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 714251377
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30300c100c0c3000300cd
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 714259377
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f3000830200380c10034c0c00c0c3000040cd
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 714267377
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302003803303040cd00c0c303030002
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 714291377
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3000cc00f300038000200c080c0e03304330c003040330000c030300c03000cd
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 714299377
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030103c0400c10cfc03ff0000c030300c3c0300c
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc033303ccc030203f34000203008000e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 714307377
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302003803303040cd00c0c303030002
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 714315377
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334300c0030433f0000c030300c3c03ff0
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc033303ccc000e03f34000200c080033
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 714331377
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302003803303040fd00c0c303030002
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 714339377
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c3d03f70fdf0040c100c0c3030330c1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303803303cc00e0c0b3023c0b00e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 714347377
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030330c1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf00ecc08f020038c0e
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 717467377
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0800e00cc0c100c0c3030300cd
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 717547377
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc080fdc3f40c100c0c3030330c1
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e3c0800ec038033
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 723843377
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x380f303040303030302
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 727147377
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc30403dc0f70013004c0c00c0c3000040c1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33038033c0ccf020038302c008c02cc0b00e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 743043377
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c0803e300403030300c1
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 746251377
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400230300c100c0c3000330c1
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc03e0c0b3023c0b03e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 746259377
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03370cd00040c100c0c3030330c1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0803e3008302cc0b03e
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 746267377
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c0203370cd030403030c0c0cc304302
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 746291377
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd03307330c00304c0cdcc03333300c0300330000c330300ccc0330c
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3330f8c033303cc003e300f83302cc0080302ccc080c3e
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 746299377
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800c1303343002cc0303301000c330300c0333301
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3330f8c033003ccc03e0cc0b3302000f80c3e
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 746307377
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c0203370cd030403030c0c0cc304302
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 746331377
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c0203f70fd030403030c0c0cc304302
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 746339377
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c3d03f70fdf0040c100c0c3030330c1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f300fb03ecc08f02fc08c3e
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 746347377
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd30080c100c0c3030330c1
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cc03ecc08f02fc0b03e
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 749467377
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0f8f0200f8c330c0b0c13334c0c00c3c300307302
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 749547377
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f300fbc3e30cccfdf3f4c0c00c3c300304302
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 755843377
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc03e0f043020cf8ccc3f30c0c00c00f03c300c1
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 759043377
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf80f303040303030302
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 2042243377
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e03cc30200c0c0c03040c2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 8442243377
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e03cc30200c0c0c03040c2
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 16122243377
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e03cc0c100c0c0c3004302
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 21242243377
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc33e030803e03cc3c13f300c13c3003003c0c0c3330302
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 22522243377
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc30200c0c0c03040c2
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 23802243377
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc30200c0c0c03040c2
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 25082243377
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc30200c0c0c03040c2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 765443377
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf80f303040303030302
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1984643397
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f03040303030302
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 4544651397
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0020c0803330300c100c0c3000300cd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 4544659397
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f000830200cc0c10034c0c00c0c3000040cd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 4544675397
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30200cc0f303040cd00c0c303030002
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 4544691397
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f033cc000f000cc000200c0800f303304330c003040330000c030300c03000cd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 4544699397
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334030103c0400c10cfc03ff0000c030300c3c0300c
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ccc0f33003cc030203f340002030080033
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 4544707397
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30200cc0f303040cd00c0c303030002
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 4544715397
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334300c0030433f0000c030300c3c03ff0
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f33003cc003303f34000200c080333
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 4544731397
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30200cc0f303040fd00c0c303030002
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 4544755397
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030330c1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03c0f3cc08f0200cf0f3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 4544779397
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c03f30003c003303c0800c2003cc000200f0400fd0c33000300c0c0300c003040302
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 4544795397
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f03cc0c200cc3f300080c103f4c0c00c0c303330302
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 8384643397
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f03040303030302
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 9664755397
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403d30f7c3d303000100c0c30f0c00c1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f3003cc0f00ccc33f3f40020c0bc33
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 16067843397
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e03cc0c100c0c0c3004302
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 16083843397
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e03cc0c100c0c0c3004302
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16103043397
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc0c100c0c0c3004302
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16115843397
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13f30c013c04f0c00c00f03030ccc
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc03e0f04fc10c0833e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16119043397
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc0c100c0c0c3004302
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16122243397
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e03cc0c100c0c0c3004302
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16125443397
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e03cc0c100c0c0c3004302
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 17344651397
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3040cdc334c0c00c0c3000300c1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0f300ff033cc08f0200cc0f3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 17344659397
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03370cd00040c100c0c3030330c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f3c080333008302cc0b033
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 17344675397
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0f300ff033cc08f0203ccc0203370cd030403030c0c0cc304302
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 17344691397
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd03307330c00304c0cdcc03333300c0300330000c330300ccc0330c
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f330fc003f033ccccf3300fcc033003cc3302cc0080302ccc08c0f3
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 17344707397
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0f300ff033cc08f0203ccc0203370cd030403030c0c0cc304302
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 17344731397
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0f300ff033cc08f0203ccc0203f70fd030403030c0c0cc304302
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 17344755397
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd30080c100c0c3030330c1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3cc03fc0ff033cc08f02fc080f3
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 17344795397
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf020c0b0fd300b302c307ccc0304c0c00c0c3033300fd
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfc03fc0ff33f3fcc3f3cfcc0f3f30b033c3cfff3
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 18624691397
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300c10337ccc3c33f0c3330fcc
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf33fccc0f300ccc333f37fcd0c0bc33
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0fccff3ffccc3f
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 18624699397
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3fc3ff0f033f3033c3c3000c0c303cc3cf0
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c343010307fccf330fcc000400d
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf3300ccc33f0cffcd00083cd3337ccd3f34302
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfcff3ffcfcf303cccf30fcc03f
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 18624771397
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43c133f7fcc0f30fcc0304ccc3033c0c0fc0030f0c0cf03fc3ccc
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3fffcc03ff0fc3f333cfcf30ccc30230cfc3303ccff3
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 18624779397
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f40c10f07cfd3f30cccf330c0c00c3c30f033fcc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33f3fcfcf30fcc0f330cfc3333cfff3
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 21184643397
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0f30f043020fccccc3f30c0c00c00f03c300c1
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 22464643397
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc03f03040303030302
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 23744643397
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03080f303040303030302
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 25024643397
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc03f03040303030302
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 711067437
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd30f000100c0c30f0c00c1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c03803303ccf02c008302cc0800e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 714267437
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c3c00c0c30f0c00c1
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c0b00e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 717467437
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c3c00c0c30f0c00c1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c0b00e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 727067437
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c0380330c08ccd000800e03040013007c3000c0c3030f00cd
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 743067437
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b03e33340c1c304c3c00c3c303004302
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 746267437
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c3c00c0c30f0c00c1
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 749467437
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cf03ecc08f0230cf0c13334c3c00c3c300304302
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 1984675437
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf00fcc08f0203cf0c13334c3c00c3c300304302
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 4544675437
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c3c00c0c30f0c00c1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0f3003c0330c0b3023c080f3
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 8384675437
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccd0c080f330f00c100c0c30f0c00cd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 17344675437
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c3c00c0c30f0c00c1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0f300ff0330c0b3023c080f3
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 21184675437
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1f3f3c3c33f0ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0fcf03fc3fffcd0c083cd3337ccd3f340f3
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 704691437
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf3c3cffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33f37fcd0c08ccdf337ffcf3f0ffc03043cd
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 704699437
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013ff3ffc0004cfcf0f0f3cfcf3cfc
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfc340cd333430d0034c0df034f0d
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3023f37fcd0008033
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 733507437
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0fcf0f3f03ffc0303c0fcc0f0f0000c0f0300ccc0fcf0
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f0e030cc00f30ff3403020c3340ccd0cf34030e
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 765507437
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0303c0ccf0f3f0000c0f0303c3c0fff0
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0f3e003cc03020c33433cd0ff34033e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 4544715437
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334303c0030400cd0c3c033f0000c030303c0c03ff0
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0f33003cc000f00308003303f34000200c080333
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 8384715437
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f3c33f3c3c00f0c3c3cf0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f03cc3020ccc3f33f37ccd0f340cdfff00c13337fcd
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 9664715437
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfff00010307cfc3cf3f3c33f0ffc
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023f37fcd000bccdf0340cd33343cd
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0ccc0f30fccc0f
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 10944715437
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0f33003cc030203f340c0200ccc30cd0c0f000c10cfc000303c0c030f00ffc003cd
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 21184715437
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3f30c080f30cffccd3f343c1fff00c13337fcd
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22464715437
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0fcc33303cc33fff343cd3f34ccd03040cdf334302
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23744715437
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00c080cc2003cc00c1000c0f0300c0f030cd
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 714339437
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d30f3c0100c0c30f0c00c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0ef038033cc08f02f3f70020c0bf02
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 746339437
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3d30f3c0100c0c30f0c00c1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033cc08f02f3f7c020c0bf02
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 711147437
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd30f300100c0c30f0c00c1
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc0ec0cc0f33c0bf02f008302cc08c0e
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 714347437
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f03803303cff020c0b3023c08c0e
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 717547437
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f4c3c00c0c30f0c00c1
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f03b03303cff020c0b3023c08c0e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 727147437
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f4c3df0f40c1c307c3000c0c3030f003d
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3303bc0ec0cf3023c0bc02f3f4c020c0bf02
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 743147437
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03cfcfd0c08c3ef0040c100c3c3030f0cfd
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 746347437
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 749547437
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc302f0fbc330304cfd00c3c3030f3cfd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 4544755437
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03cf0f3303ff020c0b3023c08033
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 17344755437
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00c100c0c30f0c30c1
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cf0f330fff020c0b3023c0b033
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 704771437
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080f333f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 704779437
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc30203ccffd33f7cfd0ff7ffd
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 707987437
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333f43020f380fc00c3c3030f00c1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 723987437
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc0fce003cc03020c3f43ffd00f3800c10c0f03f3c3cfc000303c0c00f303ffc00cc1
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 739987437
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80f30ffbcfd0c08ffe0304cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 743187437
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3020ff80c100c3c3030f0cfd
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 755987437
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe03cc3020f04cfdf3f43fe
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 759187437
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac6a35b62b0cfa80038acac6a000e2b0cfa8d6d8ac019e0001231f58800048c00000000600cf48000180ac520000602358800048c
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd77919019e01aeb70067adabadc0000000c805f58adabab4ac6ad5b62b1f58806bab48d6201aead2358adabab4
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891932825772) c952tll c952tlr
noncomputable def c952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190c08067b56d5d57d62d5b5756358b56d5d5019e35b5755f588d6d5d5019e000d695f5880035a58d62000d6963588d6d5d5
noncomputable def c952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x335777cbac6ab6adb180030003793000c35ddf2eb1a806b6c6000c01aeef80032dabbbe33ea01adb18cfaadab6c6
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49226498) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56064281) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6aee35ddab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x158d4cfac6b17d62033c0030000), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891932825772) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trl.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trr.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49226498) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56064281) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 8384795437
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fcc30203cc3cf3ff7cfd0ff40c13ff3ffc33f7ffd
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 9664795437
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dfff03010307cfc3cf3f3c33f0ffc
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023ff7ffd000bcfdfcf40fd33f43fd
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0ccc0f30fccccf
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 21184795437
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc3020f04cfdf3f40f3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 22464795437
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4302f3f43fd3ff40f3
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 23744795437
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00c080fc2003cc00c1000c0f0300c0f030fd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 707867457
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f03fc00f0c3c03f30f00fc0c3000c303003c33f0
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dcf04fc1ff04cc1f3040c13007c01c3043c1
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ecc08f02fc0bfcdc00bccdc334ccd3f34302
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f300cc0f3c3cff0ec33b30ef03830e3c3b3ce
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 707947457
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f33fcc0f0c3cc3f30f00fc0c3000c303003c33f0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dcf04fc1ff04cc1f3040c13007c01c3043c1
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ecc08f02fc0bffdf00bcfdc3f4cfd3ff4302
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cff0ef33b30ef03830e3c3bfce
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 707987457
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc0ff0c3c03f30fc0fc003c00c303003c303c
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43c1cf04c3d03070c13ff0c01f004cc1
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800ec038c0e0c0b302f3f4ffdfff4f02
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30f3b3ce033b0ce3338fce
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 711067457
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00080c1c3040cd000700100c0c3030f3c01
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0800e3008302cc08c0e
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 711147457
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c30700100c0c3030f3c01
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 714251457
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cd30f0c0100c0c3000f3c01
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc0e00cc0f33c0800ec008302cc0b00e
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 714259457
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c1003400100c0c3030f3c01
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303803303cf302000b0020c08f02
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 714267457
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc337c0100c0c3030f00c1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc00e0c0b3023c08c0e
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 714299457
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x65575d75d78000654b0000001004001c54030e5d78000019530e5d75e00000654e5d75d7801a24990000032d70655e5400000d7800000000000000c015412240000003000001950000002c30019e54000c39780
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x63975d7815401957800035e05500019e00c3978154000070c3975e0551a249900000c38b4019540000381a4989264b000000303400000175d781a191954120000038094000688030e81a49
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50177) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x19500381a790801954000000121200000039781a706800065400001102e00000630e5e069e400000000031060200689200030e8194000000e5d781a710001950035e069e400000175e068602
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x68920000d7660c000070c3978156b0000063975e055ac00001975d78156b000006000003544c01957800038156b0001a20035e049a8000018c3a069e8a195412000000240c000678030e8156b
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1663729836630) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1749619695701) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x5d75e03975e030e5e00035e000c3a00000e05d75d73975d730e5d700c3970000d700030e00000c000003000000), (unpackWindows 11 4 6 0x1a200655e00019e00001c1a2499000195006892195412006550000006000000), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 3) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 3) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 3) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50177) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 3) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 3) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 3) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1663729836630) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 3) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1749619695701) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 714307457
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302303b0cdc3040cdf00403030c0c3c0307002
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 714331457
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302303b0fdc3040fdf00403030c0c3c0307002
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 714339457
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c130f7c0100c0c3030f00c1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc08c0e
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 714347457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302303b0fdc3040fdf00403030c0c3c0307002
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 717467457
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030f00c1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0ecc08f020038033
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 717547457
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc08c0e03f40c1c304c3c00c0c30f0070fd
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 723843457
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3020038c0e3007c0100c003c30f00c1
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 727067457
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f300380020c08c0e0037c010304c3c00c0c3000040cd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 727115457
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c0f0f0010030433f0000c030300c3c03ff0
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc033303ccc300e00f340fcd00c080033
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 727147457
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f7c0100c0c3030f00c1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 727195457
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c0c3cf00403d
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 730267457
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e30380c10334c3c00c0c30f004002
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 730315457
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c0f0f0010030433f0000c030300c3c03ff0
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc033303ccc000e03f34000200c08300e
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 730347457
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e30380c103f4c3c00c0c30f004002
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 2013443457
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03cc0c100c0c3cf004302
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 8413443457
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03cc0c100c0c3cf004302
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 22493443457
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0c100c0c3cf004302
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23773443457
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308c0e03cc0c100c0c3cf004302
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 25053443457
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0c100c0c3cf004302
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 739867457
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c3c00c0c30f0c3c01
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3e03cc03e0c0b3023c0b03e
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 739947457
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03cfcfd0c08c3ef0040c100c3c3030f0cfd
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 739987457
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010307c3df0f0cfc00c3c3030f3cfc
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ff8ffefff8cfe0c08c3ef0fbcfe
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 743043457
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3ef00403030f00c1
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 746251457
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd30080c1c3040cd30f0c0100c0c3000f3c01
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033fc0803e0c0b3023c0b03e
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 746259457
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000b0c100340cd0007c0100c0c3030f00c1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3e00cf0333c0bf02f008302cc08c3e
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 746267457
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc334c02f0040c100c0c3030f30c1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cc03ecc08f02fc08c3e
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 746299457
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0023cc0400c1f0337303c000c330300c0f0f001
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cfc033003cc3c3e3cc08303ecc0fb3c3e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 746307457
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3040cdc337c0100c0c3030f00c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc0bc3e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 746331457
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3040fdc3f7c0100c0c3030f00c1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc0bc3e
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 746339457
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc304c3d03f7c0100c0c3030f00c1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cff020c0b3023c08c3e
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 746347457
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3040fdc3f7c0100c0c3030f00c1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc0bc3e
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 746371457
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30c0fbc0333c00833fd0fff40302003040ffc3c004f3f0000c330300c0f3c0fd
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 749467457
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c304ccdf337c0100c3c3030f00c1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303ccc3e3c0bf02c0fbc3e
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 749547457
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30c08c3ef0f80c133f4c3c00c3c30f007cfd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 755867457
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fccc3f300fc303f3c0fcc03c0303c000c03030003c000fc
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc0334300dcc034f00dc0f04c3c10030700c100f07c3c1
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f02cfc0b0f0233c0bcf0230c0bc302f00080302c0c080f02
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3c00cc00f3000f8303ecc0fb00f3
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 755947457
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0040c1c3070fc33f0c3c00c0c3003f3cfc
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033cc08f02c3f7c020c0bf02
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 755987457
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0040c10f04cfc0ff0c3c00c03f003f0ffc
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe0c08c3ef3f4ffdfff40fe
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 759067457
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0803e30f80c100c0c3cf0040cd
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 759115457
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300ccc0f3300c0803cd03f34303e00304303c3c00433f0000c030f00ffc000cd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 759147457
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c0c3cf0040fd
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 2042243457
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc00f30f83c200f80fe0c0bc010304c3c00c003c30040c2
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 8442243457
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03f80f330f83020f08f3e0307c01fc04c3c00c03303cf3cc1
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 11002243457
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e03f80f3030430200c0c3cf0043c2
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14842243457
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 17402243457
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23802243457
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 2045443457
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c30200f8c3e3007c0100c003c30f00c1
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 4605443457
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc0c100c0c3cf004302
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8445443457
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3ef3043023cfbc01fc04c3c00c03303cf00c1
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 11005443457
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc0c100c0c3cf004302
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 14845443457
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc0c100c0c3cf004302
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 17405443457
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc0c100c0c3cf004302
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 23805443457
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c0c3cf004302
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 704651477
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c3c00c0c3000f00c1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf02f008302cc0bf02
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 704659477
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03370cd00040c100c0c3030f30c1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf02f008302cc0bf02
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 707867477
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f02003bc0203370cd030403030c0c3cc304302
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 711067477
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400200040c100c0c3030f30c1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0800e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 714267477
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd00080c100c0c3030f30c1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 717467477
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080cdc3340c100c0c3030f30c1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc08033
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
