import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c843M : Machine 4 := unpackMachine4 8872233217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x227437be51404abdf2c35227401be51404a8072c3500018b2c804892000391d012a37cb0d404480002014ea237bdf213a8bdef7c84ea2000df200000000180490e00006000004b165904ea201bdf200000003201
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44bdf26eb0008f962d5c0448df26eb011201c9a4c89d0df28e22274f7ca3880020e58b5700092c592b80020e4daa60008f936a98892000038201123963564044be58d590008000123889d00728e2
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591965124933) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf96072c4b167be437c80393def1bde01bc0018000), (unpackWindows 5 3 5 0x113a011244900020000), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591965124933) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 19112233217
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333030fcc032000f80cfe00304330d000c330300c004c0cd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 21672233217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x448dd4b4d0112ea5ad34892000371d000149ac8040005a6b201012201ba8d40005ad3590011200008040003a9359000000000601243800018000014b4d6400000003201
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x96b5a69c0020dd49c7011201b9a4c0023a969a700094b5a69c0023a934ae00094b4d2b8002000048e01136b5ad348920000382000837362980025ad34ae
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18474691405) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b52d6752c3752d69d2d3752601b80018000), (unpackWindows 4 3 5 0x11244900020000), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18474691405) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 3816233217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8374ab0c0003a55693000837360bc0004aad4830000d4a520c00055a9483011601b9a4c002000058e012001ba4d48b200003820000000c8040000000180590e0000600045800020122c8000dc740002529483
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3a551ba401ba556d5a96a5294a40018000), (unpackWindows 4 3 5 0x11645900020000), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 5096233217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032c030430c1303373001000c330300c00400c1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333c0ccfc333c3333300f8033ec0cfb3333
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 8936233217
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304c0cd0330430c1cc3043cc1cc00733300c0040330000c330300ccc000c1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf00fcf3333033cc0ff300ccc033e30cf8003e33334c032300f83333
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 11496233217
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c1303343cf0000c330300c3c03001
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c03f303fcc0f3300cc8003e0cccc0cf3
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 17896233217
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e0ccf8c03230337c0cd000f800c13c3043001000c33030cc007f0c1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc3cff333ffccffcf3fcf333fcccc33333ccfbf33eccccc0cff
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 21736233217
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1123736514044b9b29450000d8ac8040004a2b2012248000dc740004a515900112000080400039b15900000000060124380001800000d9456400000003201
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x236528a70009294a29c044806e6930008373629c00239b28a70008e6c52b800236514ae0113294a5148920000382000800012380024a514ae
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18444790085) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2529365273652945b28b9b100dc37340018000), (unpackWindows 4 3 5 0x11244900020000), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18444790085) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 7720249397
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0f800fc0c80fdc3f403ec304c010304c3000c30303030cc1
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 7720249597
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc3073001cccf03001003073330cc0f00330000c330300ccc0333c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333cc33e300f8033e3033cccfd300c8c0fd0f3073cc1033f4003e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 7720273357
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0c803ec3f70c103f40323004001c00400c00c0c30c0300c1
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 12712273217
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0323c0f7f03d303f400c1000c330300c004303d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f3c0cff0333003ff0fe003f830fe3c3f83033
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 20520273337
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc3073001333303001003073330303300330000c330300ccc00ccc
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fcccfcc33e300f8033ecc0fcccfd300c8c0fd0f3073cc1033f4003e
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 20520273537
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04c0fd0c0040ffc0fff000c100ff0c0fc0c3f033f0000c3303003fc033fc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffcffff0cffcf03f3c3fcf3ff03ff8003e00ff83ffd0cff40ffd300cb303f
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 20520273577
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03070c103f4cfcf3f00fc00c0c30c3f0c01
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fcff8ffefffbff200fb3f2c0c83f23fc83fe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 23656273217
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f03fb03200fb0fe03f70c130f4c0100c0c3003070fd
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 24296273217
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8cfd03f70fdf3f70c130f4c0100c0c300307c3d
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0ff3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 24488273217
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffcf0c03e0f0cfc3c3f70c103f4c0100c0c300307032
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 24552273217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fdc3f703203070c100c0c303004c3d
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0cc3f03ff3c3c3fbc030f0cfc3
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 24808273217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303f303fcc032000f833c3003040f3d000c330300c004c0fd
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 24872273217
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc13f070c1f0040c13304ff0ffc0cf000c0c30f3c0c01
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32fff70320cc83fdcff70fd30f40fd33f4ffd
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c3c3fcfb0fecff833eccf8c3e00fb03ef0f8f3e
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3f0ffc3f0fccff
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 25128273217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8ffd33f7cfdfff70c103f4c0100c0c3003070fd
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 25192273217
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70c1f0f4c0100c0c30f0c00c1
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f803e33fb03233f7cfdfff7c32
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c866tll c866tlr
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcfffef0cc3f33fcc0ff
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 25448273217
noncomputable def c867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030070c1
noncomputable def c867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ffdc0c83fd03f70fd33f73fd
noncomputable def c867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c867tll c867tlr
noncomputable def c867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff3f33fcfc33c3f83fecff83f3
noncomputable def c867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c867trl c867trr
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c867t⟩
theorem c867tll_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tll.values = true := by
  decide +kernel
theorem c867tlr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tlr.values = true := by
  decide +kernel
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c867tll c867tlr (by decide +kernel) c867tll_closed c867tlr_closed
theorem c867trl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trl.values = true := by
  decide +kernel
theorem c867trr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trr.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c867trl c867trr (by decide +kernel) c867trl_closed c867trr_closed
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 2600289297
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccfc0ff003330f000c0c3003c03f0
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1cf3000130070c1
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb3fd3ff4cfd30f40fdc3f43fd
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fe00f80fec3fb3fe
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 3880289297
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f73c13f070c130040c10f043cc03330cccfc003030c03f03fc33cc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0ff80fec3fb3fec0c8ffd00c83fdc3f4cfdcff403e
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 7720289297
noncomputable def c870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033003cc0ffc333f003fc33ff033cc0c33003cc33030000c0c03000cc033f0
noncomputable def c870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc10cf043cc1cf30733c1cc30400c10c304300103f30cfcccc0040cc1
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c870tll c870tlr
noncomputable def c870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8033e300c83ffdcfff4003e03ff433fdccff430fdcc0f4c0fdcc3f4cffd
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f0fcf00f3c00cfc033f03cf33ff8c3fe03ff8c0fe03cf8cf3e00ffb000f
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c870t⟩
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  decide +kernel
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  decide +kernel
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 10280289297
noncomputable def c871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330ff003303f000c0c3033c33f0
noncomputable def c871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f73c13f070c1cf30c0103043c1
noncomputable def c871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c871tll c871tlr
noncomputable def c871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032c0cb3fdc3f4cfd0ff4ffd
noncomputable def c871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3fe00f80fec3fb3fe
noncomputable def c871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c871trl c871trr
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871tll_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tll.values = true := by
  decide +kernel
theorem c871tlr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tlr.values = true := by
  decide +kernel
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c871tll c871tlr (by decide +kernel) c871tll_closed c871tlr_closed
theorem c871trl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871trl.values = true := by
  decide +kernel
theorem c871trr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871trr.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c871trl c871trr (by decide +kernel) c871trl_closed c871trr_closed
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 15400289297
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc30070c1c330ff003303f000c0c30cfc03cc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 16680289297
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc03330cc33333f03fc3c3000c0c300fc3ff0
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1f0040c13f33fcc30070c1
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3efff703230c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcff8ffec3f8cfe0ff803f
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 20520289297
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04c010f333cc03040cccfc0ff0c3c003030c00f00fc30cc
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3fe03fb0fecffb032cff4ffd33f4c3d03f70fd0ff403e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 21800289297
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc30070c1c330ff003303f000c0c30cfc03cc
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 104289397
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04c010f333cc03040cccfc0ff0c3c003030c00f00fc30cc
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c3fe03fb0fecffb032cff4ffd33f4c3d03f70fd0ff403e
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 168289397
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc30070c1c330ff003303f000c0c30cfc03cc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f3030ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 488289397
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f040fcc0c0040c0103fc03ff0000c330300cfc003cc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c003e00ff80ffe0fff4c0320c3f433fd03ff40f32
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 552289397
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04c0fd03f3030010030433f003fc03f30000c3303000fc003cc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe03c0c0c32000f803fe03ff43ffd033f43cfd0cff4c032
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 616289397
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b2000399d0116000080400000032010000dbb48040004db7690000000006016438000180011601cda400024db1a2c
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36347130000e42100c00051c840300011a3900c0024db75b6011639b63748b20000382000800016380002108403
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552000429) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136ddb1a00739b631a38736d1c8721084200018000), (unpackWindows 4 3 5 0x11645900020000), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552000429) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 744289397
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c01c3303cccf300c1
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c881tll c881tlr
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3fe03fb0fecffb032cff4ffd33f4c3d03f70fd0ff403e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1064289397
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d03f04303d003040fcc0c00403c1033300ff0003300cf0000c330300cfc003cc
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f3300ff800fe033f80ffe300c80ffd0fff43cfd303f430fd0cff4003e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1128289397
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300103f30cfcc00f30c0cc33330c3cc0ffc333f003fc003f0000c330300cfc33ff0
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf73f3dcff040fc10ff07303d0cf043cc1cf30730c10030430c10330733c1
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03e300c8003e0fff40ffd33ff73ffd0cff43cfdcf3f40cfd0c3f730fd333f733fd
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33ccccccffe0cccc0f3330ff8ccfe00ff8cf3e30cf80f3e303f80ffe
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1256289397
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd0c3f43001003040fc103fc003cc000c330300cfc00fcc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0ffe03ccc0cf3300c8003e0cff40ffd0fff403fe
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 2600289497
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0ff003f03f000c0c3033c33f0
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1cff300130070c1
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb3fd3ff4cfd30f40fdc3f43fd
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe00f80fec3fb3fe
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 3880289497
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f73c13f070c130040c10f043fc03f30fccfc003030c03f03fc33fc
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0ff80fec3fb3fe00f8ffdc0c83fdc3f4cfdcff703e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 9000289497
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20e6dba50000dbb4804892000399d0000000c804002420faa401120000804000416d201000936bea900448073690000136dda40000360b6900000000060124380001800001082da40002360faa4
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4ac21083f012b36c20fc04ab61083f000936dd2d8002360b4b60009082d2d804a8e6d83f22480000e0800242105d5011239b5f740024db05d50112d841eb4044c2107ad0008d841754002000048e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18469291949) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26db80738420d8426d80e6d8416d82c0018000), (unpackWindows 4 3 5 0x11244900020000), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18469291949) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 10280289497
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f33f000c0c300fc0ff0
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f73c13f04cc130040c1c3043c1
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb03200fb3fdc3f4cfd0ff4ffd
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3feccf80fec3fb3fe
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 15400289497
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff00fcc3f0cfccfc0ff000c0c300fc3ff0
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1f0040c13ff3ffc30070c1
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcff8c3f03fb0fe0ffbc3f
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16680289497
noncomputable def c890tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc03f30fc33f33f03fc3c3000c0c300fc3ff0
noncomputable def c890tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1f0040c13ff3ffc30070c1
noncomputable def c890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c890tll c890tlr
noncomputable def c890trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3efff7032f0c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c890trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcffcffbffec3fbcfe0ff8c3f
noncomputable def c890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c890trl c890trr
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tll_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tll.values = true := by
  decide +kernel
theorem c890tlr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tlr.values = true := by
  decide +kernel
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c890tll c890tlr (by decide +kernel) c890tll_closed c890tlr_closed
theorem c890trl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890trl.values = true := by
  decide +kernel
theorem c890trr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890trr.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c890trl c890trr (by decide +kernel) c890trl_closed c890trr_closed
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 20520289497
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 21800289497
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 23080289497
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 104289597
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 168289597
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 232289597
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 424289597
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c0fc333f00f3c00cf0c33c33cf03ff0ccfc00ff003cc00030cc0c003300cfc33ff0
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f43fc1cff0733c1cf30433c103f040cc10c30730c1cc0040ffc33ff03001003043cc1
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c897tll c897tlr
noncomputable def c897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf8003e300fb3ffd33ff43ffd300cb33fdcf3f433fdcc3f73f3d303f430fd0f3f40ffd
noncomputable def c897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0c0fc30ff0c33c30f30f3cc3ccf0ccffe30ff80ffe333f80f3e33cf8c0fe00ff80cc3
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 552289597
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c0c3033c33f0
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c1cff0c010304cc1
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8332ccc8f32cff4ffdc3f4cfd0ff7032
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 616289597
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b2000399d0116000080400000032010000dbb48040004db7690000000006016438000180011601cda400024db1aac
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36357130000e42100c00055c840300011ab900c0024db75b6011639b63748b20000382000800016380002108403
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552000429) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136ddb1a80739b631ab8736d5c8721084200018000), (unpackWindows 4 3 5 0x11645900020000), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552000429) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 808289597
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc103ff03001003040ff0000c330300cfc003fc
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3000f803fe03ff83ffd0c3f433fd03ff4c032
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1064289597
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 1128289597
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073fc30070c1c3f0ff003f03f000c0c30cfc03fc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fec0cb3fd3ff4cfd03f70fd0ff403e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1256289597
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc103ff03001003040ff0000c330300cfc003fc
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3000f803fe03ff83ffd0c3f433fd03ff4c032
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 40297217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fe00f80fec3f4c3d03f7032cf070c10f04c0100c0c300304fc1
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 1320305297
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200fb3f2c0c83f23fc80fd03070c1f33003030c0ccc30070fd
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 2600305297
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30040c1c307ccc00c0c303330001
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200fb3f200cb0320fc8ff2
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 3880305297
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200fb3f200cb0320fc8ff2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 7720305297
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fd3333ccc00c0c30f0c0c01
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 9000305297
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307ccc00c0c303330c01
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200fb3f2c3f70320fc8ff2
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 10280305297
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7ccc3007c3000c0c3033300c1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ff8ff2ffc83f230cbc32cfc803e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14120305297
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff200fb3f2c0c83f23fc80fd03070c1f33003030c0ccc30070fd
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 15400305297
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff200fb3f2c0c83f23fc80fd03070c1f33003030c0ccc30070fd
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 16680305297
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7ccc3007c3000c0c3033300c1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffe3fcbff230c83f2cfc803e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 20520305297
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff03333cf000c0c3033c0ff0
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f70c1ff30c0103040fd
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c914tll c914tlr
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcffe0ffb3fefffbff2cfc8ff2c0cb3fd3ff7ffd0fc803e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 21800305297
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307ccc00c0c303330c01
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc803ec0fb3f2c3f70320fc8ff2
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1320305497
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc133f3cfc00c303030c0c01
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc803ec0fb3f2c3f70320fc8ff2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 2600305497
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30040c1c307cfc00c0c3033f3001
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff200fb3f200cb0320fc8ff2
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 3880305497
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff200fb3f2c0c83f23fc80fd03070c1f3f003030c0cfc30070fd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 9000305497
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c130f7c3df3f0c0100c0c3033f00c1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f0fe33fbcfeffc803e0fcb3f23fc80fe
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 10280305497
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c307cfc00c0c3033f0c01
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f8c3ef0f8ff2c0c83f2cfcbff2
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 14120305497
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40c1c3040fd33f3cfc00c0c30f0c0c01
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3fecff8ffe3fcbff2c0c83f2cfc803e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 15400305497
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307cfc00c0c3033f0c01
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff200fb3f2c3f70320fc8ff2
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 16680305497
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7cfc3007c3000c0c3033f00c1
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0fc3fecff8ffe3fcbff2f0c83f2cfc803e
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 20520305497
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff200fb3f2c0c83f23fc80fd03070c1f3f003030c0cfc30070fd
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 21800305497
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fdf3f0c0100c0c3033f00c1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3fe3ffbffeffc803e0fcb3f23fc83fe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 23080305497
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c1f0f7cfc00c0c3033f0c01
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f8cfef3f8ff2c0c83f2cfcbff2
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 104313237
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0c80fdc3f403e03070cc300400c00c0c3003330c1
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 104313257
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0103070c103330cc00c0c300030001
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0c03ec3f4032c0c80c3
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 104313277
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc300fb0fdc0c83c3c304c0103040cc00c0c30c3300fd
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 104313337
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1cc004cccc0c00400c1303333330003300330000c330300ccc00ccc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0cc33e300f8033e00f0cccfd300c8c0fd0f3073cc1033f4003e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 104313357
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c070013007301c330c0c033000c00c0c30c030001
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330c0c3c30c3c3c3cb03203cb0fdc0f40fd00c803e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 104313477
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c0103070fc00c0c3003f0c01
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0cc3ec3f703200f83c3
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 104313597
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc300fb0fdc0c83c3c304c0103040fc00c0c30c3f00fd
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 168313217
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c0c803e0f0f0c103f4c0100c0c3003070fd
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 2792313217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d03f70fd03070c100c0c30300403d
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcf0cfc3033f0c303fb0fe030c3c3
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 4072313217
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c3030070c1
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cfc3033c3c300f80fec3fb3c3
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 5352313217
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403203070c100c0c303004c3d
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f0c00f033c3c303fb0fe000f3c3
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 7912313217
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10c0073001003043330000c3303000cc33330
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f4333dcccf4303d033043cc1cf307303d
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8c33e003f8c03e333f4c032000f8033e
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f33c3333f803c30cf0c00cf
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 10472313217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff70fd30f40fd33f40c1ffc0c01f3c003030c0cf03fc30c1
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf3f0c3c3cf0c0cf0ff80fec3f8f320ccb33200fb3fe
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 15592313217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c3030070c1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c300f80fec3fb3c3
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 16872313217
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d03f70fdf0040c100c0c3030070c1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c330f80fec3fb3c3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 18152313217
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fdc3f703203070c100c0c303004c3d
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0cc3f03ff3c3c3fbc030f0cfc3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 20712313217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd3f043c1cf04c3d0304ff030043f000c0c30cfc30c1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3f0c3c3cf0c0ff0ff80fec3fb032cff4ffd00fb3fe
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21992313217
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f04c3d03070c100c0c3030043c1
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf0cfc303ff0fec0c803e03f83c3
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 24552313217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c3030070c1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c300f80fec3fb3c3
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 2856313217
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f70fd30040c100c0c3000070c1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f0c00f033c3c300f80c3c30f3c3
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 4136313217
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcf0c03e0f0cfc3c3f70c103f4c0100c0c300307032
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 7976313217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304c0fd0330430c1cc3043cc1cc00733300c0040330000c330300ccc000c1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c00cf0cf0f33c33033c033e30cf8003e333f4c032300f803c3
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
