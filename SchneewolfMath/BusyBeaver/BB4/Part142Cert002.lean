import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c151M : Machine 4 := unpackMachine4 86347497
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x86540e040b7c0086438107d4002194e041f5021771b4e06d0085dc0d381b402177134e06d0085dc81b81b4000022040c5cf0000841f1191c00001b8107c80865400000b0c0000000000c0142c8000003000002000c4647085dc00381b40
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6542c0003808400088107cf65000000003100542dc4e06d38050b71b81b4e0000008107c40150b7206d34e0142dc4d34d38050b71b4d34e0142dc0034d38021951b8102df142dc0000d38050b7034d34e0142dc0e06d380
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147696644262780) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x20f0e040c7e21951b4e040b8000881b8105e2195034e040b8000041f107022195000e040b886544d38102e0085db81b81c402170e06e0710085d381b81c5950b6d34e0716542c34d381c5950b4d34e0716542e06d381c4000000310702
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6542db4e0710d950b81b81c436542c34e0710c02176e041c336542c00e0710d950b4d381c430085c381070cc02190000d41300866041f504c00000c41c8030083db81031f9950b0000080300001f107200c02174e041c33
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2264756653182) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 445349457354865) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x206e06d38134e00d38000e08107db81b4e06c381b81b4db4d34d34c34d30034db8104e040381041f1000c40000c0000), (unpackWindows 6 3 6 0x864021721951950b000200000), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147696644262780) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2264756653182) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 445349457354865) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 89443497
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2223a328e40888e93a390000ca3288400000032018b96000e8840004e8ca21445d46526c0004519489c445c01d26c1117000058c00000000601cb400001800010019227111752749b0
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x88b28c75302233a31d4c08880037130000321d00c000328740302223a31d4c0045194646001149d1918000519438202233a4e8e40000064382445c01d18ba2e58000403
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36694473273) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4e9465003a4e9365263a4e746328c1d1801900018000), (unpackWindows 5 3 5 0x111445d172c0040000), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36694473273) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9052643497
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x115b46318e0456dd8c638115b00038e0456c01c638115b0e318e000100192a700046dd8a9c000000006024b4000018045640001631159619beb8
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8a8e31c59022b18c7164000336ec21022acdf712408a8071c590011dc32bb00000003201456ccdf63800040f0caec00111c32bb2b258003c21
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192775850208) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x476386560011bee195808a8f0cdca001038e1958004463865600011c33688000770cda2022bbec716400000643820001b760e09159007862e
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4619b757022acdba58c08ac638b33022bd8e2ccc08aefb8b33022a000e44c08a8078b330000321d00c0003b074030001866d00c08a8e38b33
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2965003830275) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37302246489) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x66fb866f7dc76388c7038e36ec0078df63d8c63188e3100e2cdbbb86470c1e1801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192775850208) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2965003830275) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37302246489) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 14172643497
noncomputable def c154tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4570000e3a115c463abb0457178eaec115c6afabb000100192a7115c007abb0000000006024b400001804564000163115c0e3abb0
noncomputable def c154tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115c6af18e87d7118c63a115c5e318e87d7178c63a1f5c0e318e8457001c63a1f5c00718e8457038c63a115c46318e8
noncomputable def c154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154999855336) c154tlll c154tllr
noncomputable def c154tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21f1d32bd00040f4caf4021e3d32bd0004474caf47d711d5e3a115c5f578e845703d5e3a1f5c0f578e845711d5e3a1f5c5f578e8
noncomputable def c154tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8ac631d6143ea01c758408a8e31d6143ea38c7586b258003d21021f7d32bd0004699eaf40000000c80408a8071d61
noncomputable def c154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173670644) c154tlrl c154tlrr
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2155111979240) c154tll c154tlr
noncomputable def c154trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17d33a8808adf57d6100000190e08000474cea243ebabc758408a8f57d61022b78c75850fade31d61022babc758408ac757d61
noncomputable def c154trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x87de3a656001118e9958087c63a656001178e99580040e3a656456401e98b8004474cf3e022a3d33b280878e3a656
noncomputable def c154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110751394) c154trll c154trlr
noncomputable def c154trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10fa8e3ac33022a01eb0cd0fa807ac33022a38eb0cc00033dd403ac96000100c0000c874030001a67500c08a8003913
noncomputable def c154trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8adf4cc7b0011a675f5c08a8f4cc7b022b1d331ec08aeafac3343eb18eb0cc08ade3ac3343eb78eb0cd0faeafac33
noncomputable def c154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37251951667) c154trrl c154trrr
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1185916502) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166828313953) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xd33dabeaf1d463a1c7401eafabc7571eafabc6f18c6311c6201c6fa6474c1e9801900018000), (unpackWindows 7 3 5 0x87d408aa2b2021f592c0040000), c154t⟩
theorem c154tlll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlll.values = true := by
  decide +kernel
theorem c154tllr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tllr.values = true := by
  decide +kernel
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154999855336) c154tlll c154tllr (by decide +kernel) c154tlll_closed c154tllr_closed
theorem c154tlrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrl.values = true := by
  decide +kernel
theorem c154tlrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlrr.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173670644) c154tlrl c154tlrr (by decide +kernel) c154tlrl_closed c154tlrr_closed
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2155111979240) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trll.values = true := by
  decide +kernel
theorem c154trlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trlr.values = true := by
  decide +kernel
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110751394) c154trll c154trlr (by decide +kernel) c154trll_closed c154trlr_closed
theorem c154trrl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrl.values = true := by
  decide +kernel
theorem c154trrr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trrr.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37251951667) c154trrl c154trrr (by decide +kernel) c154trrl_closed c154trrr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1185916502) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166828313953) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 20572643497
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b8dc806b258003c214564edf5ad11593b715dc0000000c80400446e4a9c0000edc6e81159000058c000000006024b4000018000100192a711593b7d6ac
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x461db8d7ac9b876fbdc08a8003913022bb8de44eb25e1dbec7ac96000100c0000c8740300011b90e09159007872e022a3c3b7280005c87403
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61db00f1b8dddb88f0e8dc801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 95843497
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc10030430c1cc304c03c00cf00330000c0c03030cc0c33c
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330c0c030f00cc30e00cc8030ecc00f3c03
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 102259497
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf0c03c00cf3033ccc3c0003c000c0c0300c3c3003c
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cd0033700cd00f3730c10030700c10c304000d
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f033e30cf83003c0cc8c332000cb003200cc8033e
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3c030cc0c30c30c0cc3
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 102267497
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c03c0c0f3303c0c3c330f0000c0c030f00c0f0f0
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3403cdc0f34c3cd0c30730c130cf000c1c0304f0c1
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f8333ecccf800fe00cfb033e00ccb033230cc8c33e
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3cc00cf0030c30c0cc3
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 102299497
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0680037e0456001be7611583e6f9d84560fb3e7600040064a9c000000006020b40000180456000016300043ed8a9c
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59f6c210000000c806b058003c21000137db084086cdf67e0021b37cdf80086d9f37e0021a37d9f80086d9f67e0
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36119197664) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115800786ae022a37db10400000643820000fb60e0808acdf3c410010f9becd40043ecfb35022a37cf10408ad9f3c41
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22b67da18c08a8df6863022b37da18c0005b074030010fb61b5ab0580004030000321d00c08a8003813
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1139246806) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191853882165) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3ed8b3ed37d86fb59f39be637cdf67be6f00de01900018000), (unpackWindows 5 3 5 0x1154561582c0040000), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36119197664) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1139246806) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191853882165) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 102339497
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03dfc0f430c1fc00400c1cc30730f0300f3f030000c0c0300c3c0033c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330cc33efc0f8033ecc00cc3fd00ccbf0fdcc3f4f0fd00ff4f03e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 102347497
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03c3c3c3f0f0300f030f0000c0c030f00c330f0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7f0c100ff730c100cf000c10c304f0c1
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e30cf8333ecccf80332ccff4f3fdfcff4033e
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330ff0030c30ff0fe0c3fb30fe3c3fb3003
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 105443497
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330cc33e00cc8033ecc00c00c10c304c03c000c0c03000cf330c1
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 9068643497
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x320144e001bf3411383e8fcd044e0fcbf340004006499c000000006020b4000018044e000016300043e9699c
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113800766ae022797e6d0400000643820000fa58e080898df9b41000147d2c8400065f4b21022637d2d04089d1f9b41
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681536002849) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27058000403021a37e5f68086d1f97da021b97e5f68086d1f47da0010fcd9b3a70680037da021a37d1f68086e5f47da
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22797d216c0898df485b022747d216c0043e8fa3700014b1d00c089800381344e001be8dc0043f2fa37
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13136899) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1139369678) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x65f9a3f237e5f4b65f4a3e837d1f97be8f00de01900018000), (unpackWindows 5 3 5 0x11344e1382c0040000), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681536002849) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13136899) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1139369678) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 111843497
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc30c0cc3cc00c033e30cf830c3cc30400c10c304c03c000c0c03000cf00332
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 118259497
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x83988117ce6d60e3000e0711400088117ce6d6d42c00038085839800349b5c0000000031004838c00381c453986c38117d40000800311b1c0086c38117d4086d400000b0c0000000000c0142c80000030061b5000002c30839800349b5c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x39838349760cce61b0000d44b0086c0003504db50b00000803000003107200c020e0d25d83320e3000d25dc886d40038112e61b5000e044b8e31c0000d28100838381131f4e60e0e044c7d0000000c41c09838c00349772
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426166000799341) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x38000d20e04400c40000c0000), (unpackWindows 13 3 6 0xe61b0086d839820e6186d421b50e60e00839838c20e31b50b000200000), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426166000799341) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 121443497
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30430c1cc3040cc100cf0c33c000c0c030300f000c1
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f300300cc8033e30cf830c3
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 20604643497
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b8dc806b258003c214564fdf5ad11593f715dc0000000c80400446e4a9c0000fdc6e81159000058c000000006024b4000018000100192a711593f7d6ac
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x461fb8d7ac9b87efbdc08a8003913022bb8de44eb25e1fbec7ac96000100c0000c8740300011b90e0915900787ae022a3c3f7280005c87403
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x61fb00f1b8ddfb88f0f8dc801900018000), (unpackWindows 5 3 5 0x1154565592c0040000), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 127843497
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c304033c000c0c030300f0c33c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30c0cc30f30c30c300cf8c33ecc00f30c3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 131051217
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00d0c343320fc00c100c033003c03c1
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 134267217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3003c8000e0330c00cd000c000c100c340332
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 143867217
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c303030c30e03c800e000c0320c340cd030403000043010034332
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 166267217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00f2000f80cc300c3400cd000c03030003040332
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 7852667217
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2207a3e4d4004006491d0220000e4d40886f747c80000000060008800f47c802207dd1f200000003201
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x147db289109000058e0224000da4a125800038200107a3ed040046e8fb41001147da5940000064382
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36623153461) c173tll c173tlr
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1147b612d1096f7ba2f001001b612d10900fba2f0000fb6500d1090007a2f44247dee8bc0896e8f6da8497bdef7480891e8f6da849603ef7491091f745be4425bdd16fa1258007dd284967def7480000c87403
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170648024510) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b3ef603ee8fb6f743ee803d37479e8f000e01900018000), (unpackWindows 4 3 5 0x442404400040000), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36623153461) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170648024510) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 7855867217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc80cdc33430d003700dcc370c1cc040c13cc00300cc3330c004cc1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f3c3033ccc3030f0c30f0cc030cfb33e03c8332ccc8f3200f8f03
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 131075217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c0320cc8003030400d00c00010c0430d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1411131237
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc003f00cfc030f0000c30030003c330f0
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30030cc0c33000c0ffc33ff000030c00c
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c176tlll c176tllr
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3043fcccff330fccccf300fcc33f30c3cc00f3303cc0c33000ccc0330c0cccc33033cc
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3ff4c3fd03ff403fdc3cf4cf3dc0ff4c33d00cf7033d03f04c0c100f0703c1c3f040f3d
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ccfc333c3cc3c330cccc3cf30ccf3203ccb0f320ccc80332c0cc8c332cccc80cc3
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2691131237
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30333c033200cf403fd0ccc830cc0030430f0000c3003030030c0c1
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 7811131237
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000fa648066a56d8fdd00226fa655126a50d8fdd044d4c7d159008bbe998900000c7d3281135000050c000000006026a50000180022e000e2400898003544
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x40d8fa4f0011b63e93c0000c87403022601b1ea8089bf6c7aa0001921d00c00453319dd00000190e0913531fb62900114c92e751350003629001001c67740005324382
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1074154397) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc7edf4cb1f4db1e363dfb6006ca64801900018000), (unpackWindows 4 3 5 0x22689a80040000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1074154397) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 10371131237
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c00cf0c33c03cf0c03c030f0000c30030003c330f0
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300333ff000033000c03fc30ff0c0fc033f0ccfc03ff0
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33300cc3033030ccc3c30cf0cc0c30c30c03c3000cc
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30c3cc0cf3333cccf33003ccc3330cccc0f33303cc
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0403c1c0f04c3c10030700c133f303fcccff30c0c1
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4cf3d00ff703fd30cf40f3d33f04033dc0cf70f3d
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccb333203ccb0f32c0cc8c332c3ff4cffd00cc83332
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccfcf30c0ccfc333cccc3cfcc80cc3c330c3cc3
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11651131237
noncomputable def c180tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf000fc00cf0c33c03cf0c03c030f0000c30030003c330f0
noncomputable def c180tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30000cc0030c00cc3fc03ff00cfc333f003fc33ff0
noncomputable def c180tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c180tlll c180tllr
noncomputable def c180tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ccc3333030cccc3300ccc0033300cc03c330f0c33c30c0cc
noncomputable def c180tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff300fccc3f30cfcc30f3033cccf33003ccc0f3333cc
noncomputable def c180tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c180tlrl c180tlrr
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c180tll c180tlr
noncomputable def c180trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc133f0703c130f040fc1c3304ccc1c0304c0c10330403c1
noncomputable def c180trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffd33ff703fd30ff40ffdc3cf4cf3dc0cf4c33d03cf403fd
noncomputable def c180trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c180trll c180trlr
noncomputable def c180trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0c0ccf320fccb3f32cccc80f32c0cc8c3320cccb0f32
noncomputable def c180trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333f3cc30333f0ccfc330cccc30cc0f33030330c3cc3
noncomputable def c180trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c180trrl c180trrr
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c180t⟩
theorem c180tlll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlll.values = true := by
  decide +kernel
theorem c180tllr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tllr.values = true := by
  decide +kernel
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c180tlll c180tllr (by decide +kernel) c180tlll_closed c180tllr_closed
theorem c180tlrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlrl.values = true := by
  decide +kernel
theorem c180tlrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlrr.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c180tlrl c180tlrr (by decide +kernel) c180tlrl_closed c180tlrr_closed
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trll.values = true := by
  decide +kernel
theorem c180trlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trlr.values = true := by
  decide +kernel
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c180trll c180trlr (by decide +kernel) c180trll_closed c180trlr_closed
theorem c180trrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrl.values = true := by
  decide +kernel
theorem c180trrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrr.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c180trrl c180trrr (by decide +kernel) c180trrl_closed c180trrr_closed
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 15491131237
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333df0304033d00304f0ccfc330c0c1f0033f0f03003030f0000c300303c3c030cc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fff3320330c3cff0cccbf3fd00cc833fdfccf403fd3cff4f332
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20611131237
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x88cc00336484c90003364870c00033648105cf9128340000e9f2220105c00328342e50e9f3044103c0031a106c88000140c7a88000140c4428000060000000000600282800006002e50000140c103cf911a10
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xf9108015d0d4ad6b10000000308015d0419b56e85d254ad7cd4410419b56e8410d4ad6b1092f892970b4410c19b6cac5d0c19b6cac286091d4c7c88f4003446c309819248747ce019260a441254ad7cd4
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9266392155244) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x2880dba831d28816b5930d92b96b5930d2880dab87057ce019b74c1871019b7acd92b8dab8705309819b7491002018d2e3d002088d2e3d6c88003242900208841e1d2e5000324297a880032429871019266a5
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x5d25d475cfb87109295af74125d475cfb410c92988db002091d3e5f2e51d4740635d0c92988db92f8dba8ee288f4192528a2860dba8e9a105c1923a5200001840e0200008840e0286d8192528a00002071003
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10082666054429) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8615370269) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x36e94ad24a4e9f247419b0648f912210184000c000), (unpackWindows 19 2 7 0x174941261c45d0d04392fa23d7ce21b692b8c267a89b222880a18105cb940020000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9266392155244) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10082666054429) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8615370269) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23171131237
noncomputable def c183tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc33cf0c33c03cf000fc030f0cc3c000f0000c30030c03c00cf0
noncomputable def c183tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c330f0c00c33030c30c30000cc00303ff003fc30ff0cffc0c00c
noncomputable def c183tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c183tlll c183tllr
noncomputable def c183tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc333303ccccf33330cc03330c0cc0033300cc0c3330ccc
noncomputable def c183tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0703c10030700c130304cfcc0ff300fcc0cf3333ccc3f333fcc
noncomputable def c183tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c183tlrl c183tlrr
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c183tll c183tlr
noncomputable def c183trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c3fdc3cf4cf3d00ff7033d30cf4cfc103f070fc100cf40f3d
noncomputable def c183trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccb3f3203ccb0f3233cc8c3320ccc80332c3ff4cffdc0ccb3332
noncomputable def c183trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c183trll c183trlr
noncomputable def c183trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc330cccc30ffcb3ff20330c0ff2c3fc833f2c0fc8c3f2ccfc8cff2
noncomputable def c183trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfffc33fcccff03ffc3fc3cff0f0fc3cf30c0fc333f0c0cff
noncomputable def c183trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c183trrl c183trrr
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c183t⟩
theorem c183tlll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlll.values = true := by
  decide +kernel
theorem c183tllr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tllr.values = true := by
  decide +kernel
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c183tlll c183tllr (by decide +kernel) c183tlll_closed c183tllr_closed
theorem c183tlrl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlrl.values = true := by
  decide +kernel
theorem c183tlrr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlrr.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c183tlrl c183tlrr (by decide +kernel) c183tlrl_closed c183tlrr_closed
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trll.values = true := by
  decide +kernel
theorem c183trlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trlr.values = true := by
  decide +kernel
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c183trll c183trlr (by decide +kernel) c183trll_closed c183trlr_closed
theorem c183trrl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trrl.values = true := by
  decide +kernel
theorem c183trrr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trrr.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c183trrl c183trrr (by decide +kernel) c183trrl_closed c183trrr_closed
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 7811131257
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c03330000c3303000cc33330
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c1cf330c0010030730cc0cc33330c0c3303ccc
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd033f4ccfd00ff4c33d33304c03d00cf4c0fd
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333f3332cc0c803320ccc80cc3
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
