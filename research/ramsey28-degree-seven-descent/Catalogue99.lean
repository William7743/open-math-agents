import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Catalogue99

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def graph (rows : Array Nat) : SimpleGraph (Fin 28) where
  Adj u v := u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
  symm := ⟨fun {u v} h => ⟨h.1.symm,
    by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (rows : Array Nat) : DecidableRel (graph rows).Adj := fun u v =>
  inferInstanceAs (Decidable
    (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))

/- The number of vertices other than v with exactly one common neighbor with v. -/
def h1 (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj] (v : Fin 28) : Nat :=
  (Finset.univ.filter fun u => u ≠ v ∧
    (Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w).card = 1).card

abbrev root : Fin 28 := 27

def Verified (rows : Array Nat) (other : Fin 28) : Prop :=
  (graph rows).degree root = 7 ∧ (graph rows).degree other = 7 ∧
  h1 (graph rows) other < h1 (graph rows) root

theorem verified_of_counts (rows : Array Nat) (other : Fin 28)
    (hr : (Finset.univ.filter ((graph rows).Adj root)).card = 7)
    (ho : (Finset.univ.filter ((graph rows).Adj other)).card = 7)
    (hlt : h1 (graph rows) other < h1 (graph rows) root) : Verified rows other := by
  have hdeg (v : Fin 28) : (graph rows).degree v =
      (Finset.univ.filter ((graph rows).Adj v)).card := by
    rw [← (graph rows).card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact ⟨(hdeg root).trans hr, (hdeg other).trans ho, hlt⟩

/- Source archive SHA-256: 9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5. -/

/- Source line 8303, A = [3, 10, 12, 16, 19, 21, 26], graph6 = Z@O\K_GeAC_loGiA?aOF@w@Dco@OK`Q@?Q_H?OPi`@?o@?p@?sPOOWH?Q_@W -/
def case01Rows : Array Nat := #[0x8132c0, 0x2431410, 0xf2048, 0x85002a4, 0xc2322, 0x1024858, 0x4108425, 0x2288809, 0x529810, 0x4024419, 0x8802a42, 0x40505a0, 0x9044103, 0x3200415, 0x2489220, 0x10541c0, 0x8108807, 0xa00326, 0xa09814, 0x9104094, 0x2290148, 0x8562080, 0x4a0410a, 0x3460401, 0x488b020, 0x4906082, 0xb400a40, 0x4291408]

theorem case01 : Verified case01Rows 11 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 19848, A = [1, 10, 16, 22, 24, 25, 26], graph6 = ZHOXM_BhKCD??t@JI?\O@@HCB@Q?CWOpZQ?@EI?cp?C?h?@G?oL_@HD?AaS_ -/
def case02Rows : Array Nat := #[0x2508680, 0x8144094, 0x1008a4a, 0x7040a4, 0x688822, 0x812258, 0x121524, 0x82110b, 0x6122c0, 0x4081125, 0x8a82041, 0x6013014, 0x1044ac0, 0x1024d20, 0x208b00a, 0x4034015, 0x80c8920, 0x20ca0c0, 0x4631002, 0x134610, 0x508004b, 0x3040518, 0x8840119, 0x74004a0, 0x8b03004, 0x8a24801, 0x8948a00, 0x7410402]

theorem case02 : Verified case02Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 41694, A = [2, 3, 4, 16, 22, 24, 26], graph6 = ZGOXE_JHMc?B@Hoc@G\GHo?agAA`?g?pSYCG?QD??EBaChA?cGch??B_w_g? -/
def case03Rows : Array Nat := #[0x203a480, 0x52494, 0xa028242, 0x89404a0, 0x8124122, 0x6009218, 0x5102504, 0x420410b, 0x8412d0, 0x1082924, 0x28084b, 0x4909600, 0x434920, 0xc04243, 0x108b090, 0x244825, 0x8981003, 0x4241015, 0x10a810a, 0x4454600, 0x410858, 0x1c28480, 0xa383000, 0x2212908, 0xa244240, 0x1c00025, 0x80a08e0, 0x541001c]

theorem case03 : Verified case03Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 66364, A = [8, 13, 16, 17, 19, 25, 26], graph6 = Z@OWM_JOdHsOADs??EhCEeCCD?ocCI?WCD?PICOlS?AACOdP@ADw?Gg?HS@O -/
def case04Rows : Array Nat := #[0x2412c80, 0x3082290, 0x2608c08, 0x8520a4, 0x611122, 0x1120458, 0x448b20, 0x412010b, 0x88044d0, 0x215442, 0x4080325, 0x1085045, 0x4848a10, 0x820c00b, 0x6022b00, 0x133044, 0x9008219, 0x884c0a0, 0x22a1048, 0x8540c02, 0x2a880a0, 0x1142214, 0x4880055, 0x1521108, 0x4a10822, 0x8144007, 0x9405480, 0x60b2100]

theorem case04 : Verified case04Rows 4 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 70567, A = [1, 8, 9, 13, 23, 25, 26], graph6 = ZHO\M_ge?FOcs?@OC?WDE?FDAS_Age?AOgJA@AGs_?h__DP?G`PIOACbOcG? -/
def case05Rows : Array Nat := #[0x481ac0, 0x80a1094, 0x210414a, 0x44012a4, 0x6100322, 0xa02858, 0x4028425, 0x204240b, 0x9008c14, 0x8070019, 0x3101c0, 0x4070121, 0x110c00b, 0x818c0a0, 0x4a23004, 0x453140, 0x2888e00, 0x1404a42, 0xb08a80, 0x5212003, 0x443414, 0x24c4420, 0xb28009, 0x9454020, 0x28a1100, 0x9210094, 0x8084858, 0x6802302]

theorem case05 : Verified case05Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 70567, A = [1, 9, 10, 13, 23, 25, 26], graph6 = ZHO\M_ge?FOcs?@OC?WDE?FDAS_Age?AOgJA@AGs_?h__DP?G`PIOACbOcG? -/
def case06Rows : Array Nat := #[0x481ac0, 0x80a1094, 0x210414a, 0x44012a4, 0x6100322, 0xa02858, 0x4028425, 0x204240b, 0x1008c14, 0x8070019, 0x83101c0, 0x4070121, 0x110c00b, 0x818c0a0, 0x4a23004, 0x453140, 0x2888e00, 0x1404a42, 0xb08a80, 0x5212003, 0x443414, 0x24c4420, 0xb28009, 0x9454020, 0x28a1100, 0x9210094, 0x8084858, 0x6802602]

theorem case06 : Verified case06Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 71574, A = [1, 5, 7, 18, 21, 23, 25], graph6 = ZHOXK_JGMcT?P??FwaAE?CHKYO??w`AC[J@__CaHHO?o?I`CG_h?@hAP?IGW -/
def case07Rows : Array Nat := #[0x4a04c80, 0x800d414, 0x480a4a, 0x10304a4, 0x4120922, 0x8405058, 0x128524, 0x8188109, 0x14102d0, 0x266104, 0x44204b, 0x2052015, 0x3282022, 0x4901e00, 0x2110223, 0x48500c2, 0x28c908, 0x2880258, 0x9088e00, 0x4071084, 0x12060d0, 0x8511201, 0x2a00524, 0x942a001, 0x4941108, 0xc425800, 0x308a011, 0x2a400a2]

theorem case07 : Verified case07Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 77963, A = [1, 7, 8, 9, 12, 13, 14], graph6 = ZH?XK_gC?Foc?`eAS_EH??p?WAq?aXO_p?KDcg?g?Bp@Y_@OAgTqCa?CgOP? -/
def case08Rows : Array Nat := #[0x220e880, 0xb148004, 0x408414a, 0x2222a4, 0x28a2120, 0x400c858, 0xa11424, 0xc810409, 0x8208c14, 0xa8c0408, 0x11023c0, 0x911121, 0xf020840, 0x8440419, 0x9420025, 0x4a0123, 0x24c08c0, 0x14d018, 0x4232202, 0x1118214, 0x6a0c02, 0x1140149, 0x491e000, 0x1400ad0, 0xa85402, 0x11213, 0x4410a4, 0x7382]

theorem case08 : Verified case08Rows 4 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 81110, A = [7, 13, 14, 20, 22, 25, 26], graph6 = ZHO[M?geAC_lS?EA@OsHAOCK`G_f?T?IC?QTAoAM`??cQw?@?@bgA_C_cPg? -/
def case09Rows : Array Nat := #[0x24882c0, 0x411494, 0x28a010a, 0x443224, 0x206322, 0x5008858, 0xa44421, 0x8260803, 0x4448814, 0x910419, 0x2022a42, 0x8845a0, 0x690400a, 0x8888418, 0x8031850, 0x112121, 0x424c202, 0x5104484, 0x10901c8, 0x4142805, 0x82a9200, 0x25100d0, 0x920010b, 0x1003a44, 0x2c60020, 0x9201405, 0x80b1120, 0x6506080]

theorem case09 : Verified case09Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 100311, A = [4, 10, 11, 13, 22, 25, 26], graph6 = ZHOLGageAC_kc??ogg?hQGDiH?Wd@I?iCdI@O``@?`_`HO@?GQKp??`q?CGo -/
def case10Rows : Array Nat := #[0x6021340, 0x2284414, 0x51014a, 0x4049284, 0x8820322, 0x210c850, 0x242425, 0x926808, 0x1048815, 0x490419, 0x8908242, 0x82901a0, 0xb12009, 0x90890c0, 0x44500a2, 0x422528, 0x1025a04, 0x258091, 0x20a4148, 0x4142a02, 0x10814a4, 0x1421842, 0x8a0c204, 0x6401490, 0x6312100, 0x9840023, 0x9884009, 0x6402c10]

theorem case10 : Verified case10Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 101728, A = [5, 7, 9, 19, 24, 25, 26], graph6 = ZHoWC_JSd@sOPOAS?PXHAPBR??o`IHO?YAAR?L_OM?GAOBAg?GbAB_BI?CF? -/
def case11Rows : Array Nat := #[0x1120c90, 0x4031214, 0x1088c0a, 0x48402a4, 0x2082123, 0x8419018, 0xd04b00, 0x8403109, 0x2484d0, 0x820244a, 0x2014305, 0x2250045, 0x23040a2, 0x5c290, 0x5023440, 0x922124, 0x882c22, 0x4cc003, 0x1122908, 0x8330014, 0x40c9041, 0x4881b00, 0x70200e0, 0x3218048, 0x8c44005, 0x8c01c10, 0x870400a, 0x70802a0]

theorem case11 : Verified case11Rows 12 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 106699, A = [2, 4, 6, 12, 22, 25, 26], graph6 = ZHO[Ea_eAC_l_AS?_kOCbEgAc?XSB??kTE?@GOe?HAAr?aC?AHB?DOK_L?s? -/
def case12Rows : Array Nat := #[0x8213c0, 0x102494, 0x826010a, 0x8122a4, 0x8850222, 0x524818, 0x8158401, 0x420480b, 0x4414805, 0x2088419, 0x5001a42, 0x28805a0, 0x8286401, 0x244900a, 0x10491a0, 0xa26240, 0x2a0158, 0x5018025, 0x4086054, 0x551a00, 0x6880062, 0x2419084, 0x9282120, 0x1108819, 0x2c24400, 0x9302a00, 0x8160580, 0x6401054]

theorem case12 : Verified case12Rows 4 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 115213, A = [3, 4, 11, 14, 21, 25, 26], graph6 = Z@O\I__e?FwcaWOA?S?CmHSYO@`QGKGADO?p?AbID_A__SPAWD?g?OHk@?Go -/
def case13Rows : Array Nat := #[0x20a1a40, 0x4502890, 0x6050148, 0x81202a4, 0x9041222, 0x890858, 0x40c425, 0x105140a, 0x1405c04, 0x418419, 0x42023c0, 0x8048123, 0xa08191, 0x20b8402, 0x8930140, 0x1103a40, 0x2062a4, 0x1246009, 0x8a0894, 0x4542021, 0x228c00a, 0x8531400, 0xa80342, 0x6445020, 0x6028190, 0x9902005, 0x9880406, 0x6204818]

theorem case13 : Verified case13Rows 11 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 115425, A = [6, 7, 14, 18, 19, 25, 26], graph6 = ZHO\I__a?FwcAWOA@C?CmHSYO@`?[LOA?OGpPK@SA@C_O`cEGCBp?_GaAW@_ -/
def case14Rows : Array Nat := #[0x24a0a40, 0x2202894, 0xd014a, 0x51200a4, 0x1085222, 0x2210858, 0x8808425, 0x841140a, 0x1205c04, 0x4218411, 0x1423c0, 0x848123, 0x6048190, 0x40b8402, 0x8530110, 0x1103a40, 0x8062a4, 0xa46009, 0x8421c04, 0x8302015, 0x288c408, 0x4a0322, 0x5244081, 0x5130840, 0x2c08118, 0x9101023, 0x8c03208, 0x60c40c0]

theorem case14 : Verified case14Rows 3 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 126475, A = [0, 2, 13, 14, 20, 23, 26], graph6 = ZHOWM_GhK_T??tCG_dOFGAEVQ?`FOAGICOOPa_GHA?Q`@O`P?SD?@BggT?@G -/
def case15Rows : Array Nat := #[0x8220e80, 0x50a0094, 0x8440a0a, 0x1224a4, 0xa10922, 0x1084258, 0x4269020, 0x44900b, 0x404e210, 0x111125, 0x4854009, 0x2089015, 0x806ac0, 0x9091108, 0x8221520, 0x11109c0, 0x240a610, 0x280404b, 0x20805c4, 0x542822, 0xa288208, 0x1504051, 0x4a90084, 0x9421410, 0x2a0a022, 0x5170800, 0xa400542, 0x4906005]

theorem case15 : Verified case15Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 131544, A = [0, 1, 2, 5, 9, 24, 26], graph6 = Z@O\M_gEAC_lSG`ID??Ed_@gBoGOOu?H?cQBC?Pr?AoP?oB??X`Cg?Q_HCEG -/
def case16Rows : Array Nat := #[0x88920c0, 0x8481490, 0x8504148, 0x22012a4, 0x844322, 0x8102858, 0x2028425, 0x402880b, 0x2023814, 0x8128418, 0x4042a42, 0x8905a0, 0x91810a, 0x1600521, 0x5098014, 0x4452c0, 0x465801, 0x12103c0, 0x1318410, 0x2304803, 0x40c1224, 0x48e2008, 0x281a006, 0x1601811, 0xa866000, 0x5480148, 0xa304480, 0x5000227]

theorem case16 : Verified case16Rows 19 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 133533, A = [5, 6, 20, 23, 24, 25, 26], graph6 = Z@oWC_JSdHsOP@c_@WAGB?LDb?G_TSG`Gg@BOR?GO?KqCQ@GScAG?yCGCgH? -/
def case17Rows : Array Nat := #[0x882c90, 0x4229210, 0x3120c08, 0x8422a4, 0x504123, 0x8089418, 0x8026b00, 0x1224109, 0x48104d0, 0x109044a, 0x240325, 0x4211045, 0x3840822, 0x6108049, 0x20c80d0, 0x1816022, 0x2068b00, 0x4900c6, 0x515408, 0x4124221, 0x82c2014, 0x2500c82, 0x5a60010, 0x8409109, 0x8409284, 0x8217004, 0x8482902, 0x7900060]

theorem case17 : Verified case17Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 134319, A = [0, 4, 9, 11, 16, 18, 23], graph6 = ZHO\I_gCADch_DA__MMG@CATCAgFC@?aeOC`_W@SOOKA?ABPGOHGSAA`OOCg -/
def case18Rows : Array Nat := #[0x8709040, 0x1028494, 0x208094a, 0x9102a4, 0xc402122, 0x1028858, 0x4042425, 0x224480a, 0x1244414, 0xa085408, 0x410b42, 0x81014a4, 0x4062a01, 0x1095050, 0x12a380, 0x894023, 0xa02a408, 0x615022, 0x84811c0, 0x34a204, 0x5084809, 0x8a0181, 0x2860411, 0xd608008, 0x2902122, 0x5410284, 0x2901050, 0x850a11]

theorem case18 : Verified case18Rows 25 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 136120, A = [7, 9, 11, 19, 21, 24, 26], graph6 = ZHOWM_JOdHsOASs?CEGCUCL?WCtGCQC?K?N@@?KLO?Q_GFC@?oBOG@crO??g -/
def case19Rows : Array Nat := #[0x4442c80, 0x2082294, 0x444c0a, 0x40320a4, 0x4421122, 0x1240458, 0x4088b20, 0x880110b, 0x20144d0, 0x8015442, 0x108325, 0x8130045, 0x1148290, 0x110c00b, 0xa22304, 0xa23440, 0xc40b08, 0x208c818, 0x2091025, 0x8560042, 0xa83c00, 0xa50c020, 0x1290015, 0x511c080, 0xac03020, 0x5260102, 0xa800059, 0x5280a80]

theorem case19 : Verified case19Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 136258, A = [0, 3, 5, 6, 21, 24, 25], graph6 = ZHoGC_JScGsO@PH_@AWH_GoL@HO_G[c?`D?BGGHGoSOd@OW?@SJOJGOWCWO? -/
def case20Rows : Array Nat := #[0xc080c90, 0x6120214, 0xa1280a, 0x84c0284, 0xc04123, 0x810b410, 0x8092b00, 0x131109, 0x62080d0, 0xc44a, 0x2c20221, 0x3041045, 0x4c048a0, 0x5024064, 0x2213210, 0x10b0320, 0x44c0c4, 0x24a482, 0x4930808, 0x2908049, 0x12c00a2, 0x8524104, 0x1211418, 0x10c1414, 0x8d0a800, 0x8084d02, 0x43103, 0x3200069]

theorem case20 : Verified case20Rows 20 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 151757, A = [1, 3, 9, 16, 22, 25, 26], graph6 = Z@OWG_JhMc@?SdX?O?WAx_o?gGg`IQG?Mi?PpP??@AH`@P@G_Gd_POOcCcG_ -/
def case21Rows : Array Nat := #[0x2314600, 0x8283410, 0x5122208, 0x80414a4, 0x920922, 0x282258, 0x1111520, 0x2218108, 0x44402d0, 0x8009125, 0x82804b, 0x6249010, 0x804a4a, 0x2444026, 0x502b001, 0x104e80, 0x88600c1, 0x494414, 0x1092908, 0x6160022, 0x488055, 0x14008a3, 0x8b22100, 0x5411410, 0x2a44044, 0x9082881, 0x8884904, 0x641020a]

theorem case21 : Verified case21Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 151757, A = [1, 3, 15, 16, 22, 25, 26], graph6 = Z@OWG_JhMc@?SdX?O?WAx_o?gGg`IQG?Mi?PpP??@AH`@P@G_Gd_POOcCcG_ -/
def case22Rows : Array Nat := #[0x2314600, 0x8283410, 0x5122208, 0x80414a4, 0x920922, 0x282258, 0x1111520, 0x2218108, 0x44402d0, 0x9125, 0x82804b, 0x6249010, 0x804a4a, 0x2444026, 0x502b001, 0x8104e80, 0x88600c1, 0x494414, 0x1092908, 0x6160022, 0x488055, 0x14008a3, 0x8b22100, 0x5411410, 0x2a44044, 0x9082881, 0x8884904, 0x641800a]

theorem case22 : Verified case22Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 154253, A = [3, 8, 11, 14, 16, 23, 26], graph6 = ZGO\M_ga?Fw_cGGP@?YD@HSCOPQ?SX_X?QPAh?H?B?B`OO`?BCLa?OogaO@G -/
def case23Rows : Array Nat := #[0x2201ac0, 0x4048894, 0x292142, 0x81a10a0, 0x2804322, 0x4210858, 0x908425, 0x41240b, 0x8409414, 0x4130411, 0x10c03c0, 0x9082023, 0x4844109, 0x2124884, 0x828b010, 0x1034142, 0x80482a4, 0xa4a208, 0x2131402, 0x2404c0c, 0x1442248, 0x1424025, 0x4b80180, 0x9421050, 0x2b08c00, 0x50c2011, 0xa401222, 0x4814908]

theorem case23 : Verified case23Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 156931, A = [1, 5, 9, 10, 19, 25, 26], graph6 = ZHOXM_B?Kc?BhHocTA?EGPHG?Joo_L??sgc?@O@WOs?y?AD?`GdEGS?_GHT? -/
def case24Rows : Array Nat := #[0x887480, 0x8812094, 0x18504a, 0x28404a4, 0x2544022, 0x8211058, 0x100a524, 0x420810b, 0x21112c0, 0x8446900, 0x8420849, 0x1119600, 0x420925, 0x6020243, 0x1030215, 0x28a08c0, 0x4084922, 0x24f400, 0x50a0218, 0x8258005, 0x4a00914, 0x15a00a0, 0x4a01610, 0x150800b, 0x2a44840, 0x900a118, 0x8552080, 0x6080622]

theorem case24 : Verified case24Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 158235, A = [3, 10, 12, 17, 22, 25, 26], graph6 = ZHOWI_GhMCP??tcGcdOFGAEDAc?_@YGAc@@kCH?\O?`?J?RH@Q@io?OWO?QO -/
def case25Rows : Array Nat := #[0x6402e00, 0x40a0494, 0x340420a, 0x82420a4, 0x2410922, 0x1084258, 0x6029420, 0x290900a, 0x22e210, 0x811125, 0x8814043, 0x1229011, 0x8006ac0, 0x1181109, 0x141524, 0x4909c0, 0x1148610, 0x8140942, 0x48b4008, 0x224a022, 0x636080, 0x4980908, 0x8908015, 0x1640680, 0x4812824, 0x80800d5, 0x9240043, 0x6421408]

theorem case25 : Verified case25Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 165758, A = [0, 1, 2, 4, 14, 19, 26], graph6 = Z@?[MagWacPBGpSG__gOa?QCCqGBP__?LcCHA_IT?Og`W?Dp?_CCGK@_AHOo -/
def case26Rows : Array Nat := #[0x94009c0, 0x9102680, 0x8501308, 0x20824a4, 0x8a08920, 0x1124058, 0xa01621, 0x85100b, 0x2062015, 0x4028846, 0x45084a, 0x105611, 0x10228c4, 0x400d10a, 0xa242820, 0x2452210, 0x4328480, 0x491320, 0x408c580, 0x8360008, 0x890826, 0x1494050, 0xa28405, 0x65000d0, 0x6201023, 0x180c108, 0x9852200, 0x4084017]

theorem case26 : Verified case26Rows 11 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 172458, A = [1, 10, 11, 13, 21, 22, 26], graph6 = ZHoWK_JSDHsOPPASWO@?FSGCGSg?AOcSCd?ECGg_O_b?gcP__QKGG@PoQAOG -/
def case27Rows : Array Nat := #[0x5004c90, 0x8015214, 0x2108c0a, 0x2902a4, 0x422123, 0x901458, 0x5084920, 0x903109, 0x22104d0, 0x442240a, 0x8080325, 0x8821045, 0x2888a2, 0x9048290, 0xa28043, 0x4417004, 0x106810a, 0x2114a10, 0x4b92000, 0x2441448, 0x14600a4, 0x9045108, 0x8988210, 0x24448a0, 0x2312041, 0x58a0104, 0xa048241, 0x4602c02]

theorem case27 : Verified case27Rows 15 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 173687, A = [0, 3, 9, 12, 15, 19, 26], graph6 = ZHoXK_J@Mc@JO_g@oAAI@?ISHAiHAGCGE_OHCGgQA_AC@AbE_WA?@_hc_D@G -/
def case28Rows : Array Nat := #[0x8106490, 0x449414, 0x490204a, 0x92004a4, 0x1020923, 0x4048258, 0x1081524, 0x428909, 0x2502d0, 0x8504920, 0x81084b, 0x2082690, 0xa222042, 0x1051805, 0x5228201, 0x88140a2, 0x412a500, 0x855090, 0x20a2122, 0x8740840, 0x2090205, 0x885108, 0x5880282, 0x2628404, 0x2406058, 0x5941800, 0xa414024, 0x4089209]

theorem case28 : Verified case28Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 177873, A = [2, 3, 4, 14, 18, 25, 26], graph6 = ZGoWC_ISdHsOPPh_GX??JcGch?QC?W`H?DOR?CpO_WCdO@D`?@P?KoAgKAAO -/
def case29Rows : Array Nat := #[0x1012c90, 0x4045214, 0x8822c02, 0x84902a0, 0x8820123, 0x1103418, 0x846b00, 0x4125009, 0x6090450, 0x230044a, 0x404325, 0x489045, 0x22108a2, 0x2208065, 0x80884c2, 0x4136800, 0x849109, 0x1248094, 0x8530042, 0x1304908, 0x8c82a0, 0x44a3200, 0x2a40c08, 0x1510054, 0x68a0021, 0x9403300, 0x9208182, 0x604401c]

theorem case29 : Verified case29Rows 8 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 179214, A = [1, 8, 11, 12, 19, 21, 26], graph6 = ZHOXC_J@Cc@Jh?scTAAM@OM?JAG@Sc__M_CG??XhH?A_?l@E?cHOU?A_o?Sg -/
def case30Rows : Array Nat := #[0x187480, 0xa01a014, 0x50504a, 0x10824a4, 0x1024922, 0x4409218, 0x402a504, 0x2028909, 0x84500d0, 0x2096820, 0x2050849, 0x8900690, 0x9060025, 0xa0024b, 0xa08215, 0x10440e2, 0x920702, 0x2910d0, 0x4289500, 0x8460209, 0x5210805, 0x8566000, 0x2a80124, 0x5416800, 0x2909018, 0x5400682, 0xa940060, 0x4281902]

theorem case30 : Verified case30Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 179248, A = [1, 8, 11, 12, 19, 25, 26], graph6 = ZHOXC_J@Cc@Jh?scTAAM@OM?JAG@Sc__Kc_@?@YIK?Cb?QAg@AB??Xg_J?D_ -/
def case31Rows : Array Nat := #[0x1087480, 0x841a014, 0x110504a, 0x8824a4, 0x824922, 0x509218, 0x42a504, 0x4028909, 0x81500d0, 0x4096820, 0x4050849, 0x9200690, 0x8860025, 0x220024b, 0x2208215, 0x8440e2, 0x1220702, 0x20910d0, 0x2489500, 0x8160209, 0x6280124, 0xd16800, 0x5240062, 0x5209018, 0x2c10805, 0x9166000, 0x8d00680, 0x6081902]

theorem case31 : Verified case31Rows 17 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 191581, A = [4, 6, 15, 17, 22, 25, 26], graph6 = Z@O\M_gA?FOc?te?saA@B@SEOGA@DIcg?GI`SF?C??TcaA`G?BK?OOpk@h?? -/
def case32Rows : Array Nat := #[0x4268c0, 0x42c8090, 0x5804148, 0x2a20a4, 0x8102322, 0x814858, 0x8081425, 0x201140b, 0x48c14, 0xa95010, 0x43201c0, 0x4281121, 0x142ac0, 0x6009019, 0x148225, 0x8816102, 0x54082a0, 0x9840409, 0x2425102, 0x2100a4a, 0x1485410, 0x1400e0a, 0x8b50001, 0x2428224, 0x2330004, 0x98c2080, 0x8012c06, 0x6428050]

theorem case32 : Verified case32Rows 13 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 194362, A = [0, 3, 11, 18, 21, 23, 26], graph6 = Z@O\M_geAC_lsGx???WF@iAH?SZ?`?I?SO`DAACGSH@?@IH@?`dGC_U?[C?W -/
def case33Rows : Array Nat := #[0x80132c0, 0x63490, 0x2052148, 0x81012a4, 0x610322, 0x1082858, 0x4408425, 0x408880b, 0x4109814, 0x2060419, 0xa10a42, 0x84205a0, 0x300410b, 0x904027, 0x445b000, 0xa241c0, 0xa4415, 0x1118a02, 0x9084206, 0x29500a0, 0x6a2108, 0xb108410, 0x2904850, 0x948a400, 0x4a61020, 0x4681204, 0xb0041c0, 0x4a40809]

theorem case33 : Verified case33Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 194970, A = [0, 1, 6, 8, 17, 21, 26], graph6 = ZHOXK_HhMCT??s@JY?WS@?ICgAI_KOAAk?[`@OAG?aksC?IE_?JPPA?a@Q?g -/
def case34Rows : Array Nat := #[0x8804e80, 0xa044414, 0x820a4a, 0x50440a4, 0x1028922, 0x2202258, 0x9009424, 0x2281109, 0x8812290, 0x501125, 0x4112043, 0x2142015, 0x40642c0, 0x484d20, 0x10b00b, 0x4494050, 0x2268500, 0x8491014, 0x49180a, 0x96a080, 0x1284e00, 0x8d100a0, 0x126a200, 0x5280105, 0x2d00058, 0x50108a2, 0xa809408, 0x4220143]

theorem case34 : Verified case34Rows 20 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 199037, A = [2, 6, 9, 11, 15, 17, 26], graph6 = ZHO[G_ge?FwchOSA?EWQAOOAG@G?eQE@Ec?X?_M??[IcG_qCgEAOAGHqC?QG -/
def case35Rows : Array Nat := #[0x4121a40, 0x2092814, 0x890110a, 0x50022a4, 0x28322, 0x101858, 0x9280421, 0x899408, 0x5004c14, 0x8044419, 0x24023c0, 0x8c00123, 0x4440a5, 0x6c40a, 0x2283300, 0x9302090, 0x1360082, 0x8c12011, 0x4893200, 0x5440c2, 0x2098025, 0x4c1c040, 0x12a1c00, 0x2260884, 0x2418148, 0x5904402, 0xa240109, 0x4028a44]

theorem case35 : Verified case35Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 207310, A = [2, 6, 11, 16, 20, 21, 26], graph6 = Z@OWC_J@Cc@JhHscTAAM@OM?g@IcCB@oAO?T@O@o?DPgw?@iC?`?HH`?@I@W -/
def case36Rows : Array Nat := #[0x1107480, 0x8da010, 0x90a5008, 0x1424a4, 0x1024922, 0xa09218, 0x884a500, 0xa08909, 0x20910d0, 0x1096820, 0x4090849, 0xa001690, 0x440925, 0x402024b, 0x2408215, 0x41040e2, 0x8420702, 0x2312014, 0x320104a, 0x300706, 0x84a8009, 0x84e00a0, 0x4b15000, 0x34000e2, 0x4840215, 0x4864900, 0xb40a400, 0x4310844]

theorem case36 : Verified case36Rows 19 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 221294, A = [2, 11, 19, 21, 22, 24, 26], graph6 = ZHOX?_J@Cc@JhHscTAAM@OIAh?MM???FS??TOM?GIAO?CcTCCD@A__EqA@CG -/
def case37Rows : Array Nat := #[0x4067400, 0x25a014, 0x802504a, 0x50024a4, 0x2024922, 0x449218, 0x204a504, 0x468908, 0xa110d0, 0x5206820, 0x210849, 0x8801690, 0x2080925, 0x48024b, 0x888215, 0x11040e2, 0x44a0502, 0x1110095, 0x8800e3, 0x8157000, 0x4aa8000, 0xa100702, 0xa8120a0, 0x1544900, 0xa828208, 0x5601050, 0xa110209, 0x5680804]

theorem case37 : Verified case37Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 224120, A = [8, 9, 16, 18, 19, 25, 26], graph6 = ZHO[MagCADc`oDC__kHC`aAUGTA_?hU???AjPCOGBG_bO?D?A_qHO@@o?cAo -/
def case38Rows : Array Nat := #[0x40311c0, 0x241494, 0x208890a, 0x8422a4, 0x8b0122, 0x2204858, 0x88a421, 0x248400b, 0x8404415, 0x8229408, 0x1010b42, 0x4421424, 0x1102a03, 0x235048, 0x410a1a0, 0x454244, 0x810a411, 0x2042a11, 0x912800a, 0x91000d4, 0xad5000, 0x4502222, 0x1a08980, 0x6500058, 0x64c1400, 0x98200a4, 0x9a04801, 0x60d0300]

theorem case38 : Verified case38Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 241771, A = [0, 5, 9, 10, 14, 20, 26], graph6 = Z@O[MAGWad[_IQ?DB??CFWGCCQHJ??CHKW@HGQXCo?kO?\O?\CGO_?FaKGGG -/
def case39Rows : Array Nat := #[0x8c009c0, 0x2010e90, 0x251a08, 0x4504424, 0x505122, 0x8060858, 0x2088621, 0x5241003, 0x5050411, 0x9022046, 0x820114a, 0x1082027, 0x828494, 0x4b08a00, 0x8a88018, 0x1417040, 0x928106, 0x691220, 0xc801a4, 0x4164840, 0x9092018, 0x2026484, 0x2068019, 0x2057001, 0x2108b80, 0x5e00042, 0xa082188, 0x4104621]

theorem case39 : Verified case39Rows 19 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 241812, A = [3, 4, 9, 11, 22, 24, 26], graph6 = Z@O[MaGWad[_IQ?\R??CFWGCCQHB??CHMG@H@EGk?OkIO?S?GDDHO?Q_?\?g -/
def case40Rows : Array Nat := #[0x5049c0, 0x810e90, 0x2051a08, 0x88044a4, 0x8105122, 0x2220858, 0x888621, 0x204300b, 0x1052411, 0x8222046, 0x60114a, 0x8082027, 0x4028494, 0x4108b80, 0x4288019, 0x1417040, 0x4128106, 0x1491220, 0xe80184, 0x2164840, 0xa92011, 0x1144620, 0xa068401, 0x514004a, 0xaa28100, 0x54800a4, 0xa817000, 0x5400a18]

theorem case40 : Verified case40Rows 9 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 246059, A = [2, 6, 12, 16, 20, 25, 26], graph6 = Z@OSM_gWadPB?P@GbOO?rs?O?qJGH@SA?H?U@XI??SB_GAwj??Bp?DOQE?@_ -/
def case41Rows : Array Nat := #[0x70108c0, 0x2050690, 0x90c0308, 0x40144a4, 0x1184902, 0x3242048, 0x8084621, 0xb0100b, 0x4222414, 0x4028846, 0x40894a, 0x241611, 0x8426880, 0x99120, 0x249058, 0x2906600, 0x822200b, 0x2911300, 0x904826, 0x2c02054, 0x8468090, 0x4149a0, 0x5381400, 0x50e8080, 0xc00035, 0x80a8023, 0x8c00309, 0x6111044]

theorem case41 : Verified case41Rows 10 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 246817, A = [9, 15, 20, 21, 22, 23, 26], graph6 = Z@?[GaGWad[_IO?\AA??FXGDi?SOo`?RBOA@@W@oUHOXG?G?hg@??Rgo`S?G -/
def case42Rows : Array Nat := #[0x4940940, 0x930e00, 0xb1a08, 0x1044a4, 0xc61120, 0x4210858, 0x1420621, 0xe03008, 0x1212411, 0x8046046, 0x40c014a, 0x1402027, 0x5108094, 0x2088b80, 0x5488208, 0x8077000, 0x2408126, 0x2208056, 0x2208611, 0xb06404, 0xa08100b, 0x80e01a0, 0x80148d0, 0x9080093, 0x2805940, 0x5172000, 0xa005421, 0x4f08200]

theorem case42 : Verified case42Rows 16 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 247248, A = [5, 6, 7, 8, 14, 25, 26], graph6 = ZH?\A_ge?FO_hOOEq?GUHGFGIAMH?IOP?`CBSH@?Go`aCggA_OK?Ccow?@@o -/
def case43Rows : Array Nat := #[0x4045a40, 0x42c2084, 0x11114a, 0xa042a4, 0x10a8320, 0x8441818, 0x9028405, 0x810940a, 0x8a40414, 0x2412019, 0x4921c0, 0xb18021, 0x20220a5, 0x1805602, 0x809a009, 0x24048d0, 0x4024e04, 0xa51050, 0x2120123, 0x2904412, 0x14c0884, 0x142090a, 0x4308620, 0x40a2908, 0x6302050, 0x90c9200, 0x9c10003, 0x60041e0]

theorem case43 : Verified case43Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 247637, A = [0, 2, 4, 10, 11, 25, 26], graph6 = Z@OHMageAC_kt?h?A@GUEWDAI?g?l@I?COgX?giQ?GiGOGS?Y@_@CGBa?GBO -/
def case44Rows : Array Nat := #[0x8023380, 0xc11490, 0x8092148, 0x4105284, 0x8028322, 0x2083850, 0xa28424, 0x108880b, 0x1300815, 0x2050419, 0x9104242, 0x84501a0, 0x24802b, 0x480c025, 0x2262408, 0x5030d0, 0x320a06, 0x1414051, 0x1885a00, 0x7400a4, 0x898508, 0x4095140, 0x60a8802, 0x2142042, 0x6060580, 0x9c04220, 0x9602008, 0x6000c15]

theorem case44 : Verified case44Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 257214, A = [0, 1, 5, 16, 19, 21, 26], graph6 = ZHO[M_g??FgccGeA?OxGeCD?H?|?GGBA@QODASGa?SESaC@?gEEI_aO?@_Cw -/
def case45Rows : Array Nat := #[0x88430c0, 0x8500894, 0x284810a, 0x1130a4, 0x2222122, 0x8808858, 0x3104421, 0x2a040b, 0x1081c14, 0xb18400, 0x44023c0, 0x4054122, 0x240c109, 0x8c419, 0xa23840, 0x1023224, 0xb020a08, 0x15c090, 0x620805, 0xa502180, 0x40a024a, 0x9044290, 0x18c1402, 0x4404225, 0x4618140, 0x4091054, 0xb900c00, 0x4290023]

theorem case45 : Verified case45Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 262209, A = [1, 4, 9, 11, 18, 23, 24], graph6 = Z@?LMagcAD_He@O__kH?ht?C_T?C@WhI?H?RXC_as?G?`Ocg?GQAQQ?_CABg -/
def case46Rows : Array Nat := #[0x10113c0, 0x8612480, 0x1228148, 0x491284, 0xa501120, 0xa94050, 0x442425, 0x210480b, 0x4084415, 0x8228409, 0x2800b42, 0x80a9480, 0xa02819, 0x20a5042, 0x104a1a0, 0x4114a04, 0x204802b, 0xc42a04, 0x8334040, 0x1102928, 0x8c8090, 0x4041226, 0x502005a, 0xc121420, 0xa484005, 0x5012490, 0x2e08100, 0x1840a12]

theorem case46 : Verified case46Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 265459, A = [2, 7, 8, 11, 15, 17, 20], graph6 = Z@OKMaGWadW_IQ?\R??CFXGCCG_oGBCAK?Qi_CD_g?B_Eo@gAOAE_B@_gCOo -/
def case47Rows : Array Nat := #[0x12049c0, 0x90e90, 0x9091208, 0x2444484, 0x2045122, 0x4430850, 0x2088621, 0xc00300b, 0x8812411, 0xb02046, 0x102114a, 0x8842023, 0x908494, 0x1088b80, 0x4128019, 0x8217040, 0x2108126, 0xa284420, 0x4380818, 0x462046, 0x8455200, 0x468201, 0x1b80028, 0x6401b00, 0x6402405, 0x1830058, 0x18440a0, 0x128984]

theorem case47 : Verified case47Rows 23 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 277561, A = [2, 10, 11, 12, 20, 23, 26], graph6 = ZHO\A_gE?Foc`OsA?SXQHODGJ@KGOqCK??oF?CdAK?@r?@@H?OT_SGAaC?YG -/
def case48Rows : Array Nat := #[0x2843840, 0x492094, 0x900814a, 0x48022a4, 0x828322, 0x1441818, 0x4a4405, 0x202940a, 0x4104c14, 0x2310418, 0x80423c0, 0x8098121, 0x82840a1, 0x102440b, 0x201b140, 0x244894, 0x864a02, 0x3120d0, 0x4118421, 0x5101842, 0x84e0300, 0x5429200, 0x2b00062, 0x9410019, 0x2a82024, 0x5404281, 0xa2c0108, 0x4901c04]

theorem case48 : Verified case48Rows 18 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 279416, A = [0, 1, 5, 8, 14, 22, 26], graph6 = Z@O[M?geAC_lAAS`_YTGCCw?dGC?CY_@ciC@W@G_?_P_KIP_G`QCA?L_AJ_G -/
def case49Rows : Array Nat := #[0x90482c0, 0x8282490, 0x328108, 0x2092224, 0x101322, 0x8028858, 0x116421, 0x834803, 0x9810814, 0x4404419, 0x2021a42, 0x3025a0, 0x104e410, 0x480184a, 0x82812c0, 0x4881025, 0x44401c8, 0x50404a4, 0xab1001, 0x114c00a, 0x2480854, 0x2444806, 0x9b10200, 0x244a180, 0x24a1101, 0x5b00408, 0xa03a200, 0x4404123]

theorem case49 : Verified case49Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 281688, A = [3, 4, 10, 12, 17, 20, 26], graph6 = ZHO\I__e?Fgc_WSADGEH??d}?DaCdDQG??@R?S@HGS?bS?A_@GJ??Dr?cGAW -/
def case50Rows : Array Nat := #[0x10a9240, 0x4a894, 0x48414a, 0x88022a4, 0x8884222, 0x4408858, 0x850425, 0x28540a, 0x4809c04, 0x250419, 0x84023c0, 0x10b0122, 0x8450181, 0x413040a, 0x1070094, 0x2110123, 0xfa40, 0xa206801, 0x2105242, 0x2100895, 0x92ca000, 0x4d20280, 0x3201424, 0x3200158, 0x4d04801, 0x4ce8000, 0xb202120, 0x4121418]

theorem case50 : Verified case50Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 281689, A = [3, 4, 10, 12, 17, 20, 24], graph6 = ZHO\I__e?Fgc_WSADGEH??d}?DaCdDQG??@R?S@HGS?bS?A_@GB??Dr?cGAW -/
def case51Rows : Array Nat := #[0x10a9240, 0x4a894, 0x48414a, 0x88022a4, 0x8884222, 0x4408858, 0x850425, 0x28540a, 0x4809c04, 0x250419, 0x84023c0, 0x10b0122, 0x8450181, 0x413040a, 0x1070094, 0x2110123, 0xfa40, 0xa206801, 0x2105242, 0x2100895, 0x82ca000, 0x4d20280, 0x3201424, 0x3200158, 0xcc04801, 0x4ce8000, 0x3202120, 0x1121418]

theorem case51 : Verified case51Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 283738, A = [0, 3, 10, 15, 18, 20, 26], graph6 = Z@O[MaGWaD[_IA?\RA?CFWGCCHhQ?GdGC?QHGQCM?E?BO?b@GGi@CAU?Go?w -/
def case52Rows : Array Nat := #[0x84049c0, 0x410e90, 0x251a08, 0x88840a4, 0x845122, 0x3020858, 0x888621, 0x424200b, 0x1092411, 0x2106046, 0x8221142, 0x4082027, 0x4508414, 0x428b80, 0x1028219, 0x8217040, 0x2128106, 0x856420, 0x90a0094, 0x2140948, 0x9291200, 0x2908484, 0x3803003, 0x4620058, 0x4544120, 0x4690220, 0xb801880, 0x4148409]

theorem case52 : Verified case52Rows 13 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 286484, A = [1, 5, 8, 19, 23, 24, 26], graph6 = ZHoWK_JSdHsOPOATYO?@Fg_CGOI?QOAGkOeA@OHGcCK?@`BG?x?AC?Xs?ABG -/
def case53Rows : Array Nat := #[0x4014c90, 0x8045214, 0x5010c0a, 0x5042a4, 0x2022123, 0x8201458, 0x414b20, 0x283109, 0x81084d0, 0x202244a, 0x840325, 0x982045, 0x15080a2, 0x1048a90, 0x120804b, 0x4097100, 0x868045, 0x1690210, 0x592402, 0xa068880, 0x2241908, 0x49240a0, 0x4861048, 0xa610c00, 0xa027004, 0x5980210, 0xa608005, 0x5880122]

theorem case53 : Verified case53Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 287320, A = [0, 11, 18, 19, 21, 24, 26], graph6 = ZHoWK_JSdHcOOPATYO?@Fg_?@K?@BXO_gWIGPOCKGCECOGd@?i@?L?Ei?B_G -/
def case54Rows : Array Nat := #[0x8414490, 0x4205214, 0x890c0a, 0x41042a4, 0x182123, 0x1600458, 0x814b20, 0x223109, 0x20484d0, 0x208244a, 0x120325, 0xa023044, 0x1508882, 0x848a90, 0x104804b, 0x4287100, 0x5140045, 0x48c0c80, 0x8436100, 0x8428214, 0xa11418, 0xa1080a2, 0x28c1021, 0x1522044, 0xa815020, 0x5600b00, 0xa03800a, 0x52c0801]

theorem case54 : Verified case54Rows 22 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 298538, A = [1, 7, 13, 14, 17, 21, 26], graph6 = ZHO[KagcAC_lAAC`_eTGCIo??oWOae?HPBACGA?iE@CB?AJ`?`EGD?HaD?WG -/
def case55Rows : Array Nat := #[0x10883c0, 0x8580414, 0x221810a, 0x48022a4, 0x851122, 0x100c858, 0x512421, 0x8510809, 0x4024815, 0x2064409, 0x4201a42, 0x20825a0, 0x110e410, 0x8041848, 0x8481320, 0x861025, 0xa00d4, 0x9118300, 0x460a210, 0x4814803, 0x22210c2, 0x9940404, 0x18440c2, 0x2688018, 0x2621021, 0x5900a04, 0xa0c0508, 0x4226082]

theorem case55 : Verified case55Rows 9 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 307332, A = [1, 10, 14, 17, 18, 21, 24], graph6 = ZGOKMaG??DchoDE__kHC`dA?GCWF_Ac@GSaOgCOXOCUEe?_eD??O?U__H?Dg -/
def case56Rows : Array Nat := #[0x12111c0, 0xa081094, 0xe08802, 0x1992080, 0x1422122, 0x914850, 0xca421, 0x404480b, 0x944411, 0x1a49400, 0xc010b40, 0x10214a4, 0x502a03, 0x2205058, 0x808a1a0, 0x2124244, 0x2420429, 0x8898810, 0xa4003c0, 0x62404a, 0x4209128, 0x8182205, 0x40d1014, 0x402032c, 0xa000a19, 0x505a002, 0x2d00480, 0x1264402]

theorem case56 : Verified case56Rows 12 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 317887, A = [1, 2, 5, 11, 20, 24, 26], graph6 = Z@O\M?geAC_KsGw?D?OCj@IWX?GO]@I_C?_TcBGGe@D?kGA_AD@O@AQ_QO_g -/
def case57Rows : Array Nat := #[0x12032c0, 0xa003490, 0x8086148, 0x621224, 0x64322, 0x8890058, 0x4408425, 0xca0803, 0x911814, 0x4088419, 0x1250242, 0xa248180, 0x404410b, 0x858007, 0x619014, 0x1106a40, 0x2026520, 0x5110098, 0x483c10, 0x21402a4, 0x86a8100, 0x904c09, 0x21440c8, 0x52021a0, 0xa828401, 0x5490802, 0xa821240, 0x5100826]

theorem case57 : Verified case57Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 329794, A = [4, 12, 16, 18, 20, 24, 26], graph6 = Z@OWK_HhMcT?C_?VgctOCSd@b?AI??@WmO?cGg?gGAw_SGS?QK@AC_S{??@g -/
def case58Rows : Array Nat := #[0x4108e80, 0x4074410, 0x4228a08, 0x1114a4, 0xa008922, 0x444258, 0xa31420, 0x1062109, 0xa84290, 0x2012125, 0x108204b, 0x96015, 0xa00e048, 0xc01e80, 0x1101922, 0x1481015, 0x8400a4a, 0x5800c6, 0x8a800a2, 0x2068d00, 0x8a24009, 0x2540144, 0x423a020, 0x5142140, 0xa80c480, 0x5281210, 0xac00007, 0x5151010]

theorem case58 : Verified case58Rows 14 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 333317, A = [0, 3, 4, 21, 22, 23, 26], graph6 = ZHOLMagEAC_lt??`CIW`As?O?gGS@l?gC`OS@AOYG_g?OpC?W?fA?pO_`F?G -/
def case59Rows : Array Nat := #[0x80911c0, 0x411494, 0x18414a, 0x8019284, 0xa040322, 0x4601850, 0x842425, 0x110480b, 0x1028815, 0x584418, 0x4220a42, 0x8825a0, 0x280402b, 0x221c840, 0x4043284, 0x4542108, 0x482200b, 0x2550500, 0x10ac050, 0x2240a05, 0xa28284, 0x9182420, 0x9028222, 0x9111840, 0x2e40180, 0x50a3010, 0xa01c420, 0x4e00019]

theorem case59 : Verified case59Rows 11 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 334076, A = [1, 3, 5, 13, 21, 25, 26], graph6 = ZHOLMageA?cHA@?k_`K_HO?cDgGdSAGgEO?`A`AGAAac`OD?SI`A_DGs?S`? -/
def case60Rows : Array Nat := #[0x41083c0, 0x8090494, 0x480094a, 0x8148284, 0x2201322, 0x88a4050, 0x2242025, 0x142080b, 0x62015, 0x1082419, 0x864a02, 0x289484, 0x4852810, 0x8405340, 0x510a420, 0x2414809, 0x1229002, 0x60105a0, 0x1081548, 0x540a22, 0x2a84009, 0x8510850, 0x4a8a080, 0x1501424, 0x2854280, 0x9128050, 0x8425005, 0x620202a]

theorem case60 : Verified case60Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 334554, A = [3, 14, 16, 19, 20, 24, 26], graph6 = ZHOXM_BhKCT??p@HW?Wp@AEbQ?HAQaGW_Gg??DHh?AR?AYcAo?BSI?Co_OPG -/
def case61Rows : Array Nat := #[0x4024e80, 0x20a4094, 0x440a4a, 0xa0280a4, 0x1118822, 0x4082258, 0x1021524, 0x104110b, 0x210a2c0, 0xa10125, 0x21d0041, 0x283015, 0x48148c0, 0xc44920, 0x820b003, 0x8c4118, 0x8421610, 0xa1004b, 0x420a484, 0x8408c22, 0x8e00510, 0x2164a00, 0x5192004, 0x112b200, 0xac000d0, 0x520050a, 0xa441021, 0x5194008]

theorem case61 : Verified case61Rows 4 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 336610, A = [7, 10, 15, 21, 23, 24, 26], graph6 = ZHOWM_BhMcD??t@JI?LODo?_CcXEAOOpMAC_H??Wp?ObC@C?C@iO?oDoOc@G -/
def case62Rows : Array Nat := #[0x4118680, 0x2014494, 0x248a0a, 0xc044a4, 0xc88822, 0x222258, 0x4141520, 0x804110b, 0xc222c0, 0x1081125, 0x808204b, 0x4123014, 0x2018ac0, 0x2044d20, 0x418a00a, 0x8025015, 0xc61003, 0x1098920, 0x10920c4, 0x264610, 0x1a04841, 0xa580024, 0x5210118, 0xa110118, 0xa560200, 0x5a03002, 0xa404841, 0x5a08480]

theorem case62 : Verified case62Rows 20 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 337718, A = [1, 12, 13, 21, 23, 24, 26], graph6 = ZHOWM_BhMcD??t@JI?LODo?_CcXEAOOpMAC_?C@gp?ObC@CH??Y?QCDoOc@G -/
def case63Rows : Array Nat := #[0x4118680, 0x8014494, 0x1048a0a, 0xc044a4, 0xc88822, 0x1022258, 0x4141520, 0x204110b, 0xc222c0, 0x281125, 0x208204b, 0x4123014, 0x8018ac0, 0x8044d20, 0x418a00a, 0x2025015, 0xc61003, 0x298920, 0x2920c4, 0x1064610, 0x1a04841, 0xa560200, 0x5210118, 0xa110118, 0xa580024, 0x5a08480, 0xa404841, 0x5a03002]

theorem case63 : Verified case63Rows 20 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 342574, A = [0, 6, 7, 11, 12, 19, 26], graph6 = ZHoWI_J@Mc@BO?hHsA?oD?pJ?OWIT@@?KbOOC`GA?AB_dA@_?a\ECaAC??qg -/
def case64Rows : Array Nat := #[0x9026410, 0x421494, 0x418600a, 0x22084a4, 0x2008923, 0x842258, 0x8310520, 0x815010a, 0x8822d0, 0x2124920, 0x84084b, 0x8212610, 0xb04a002, 0x401925, 0x258205, 0x925018, 0x30248c0, 0x4098203, 0x40854a0, 0x9460104, 0x14082c4, 0x5404848, 0x2b82002, 0x5408520, 0xb91001, 0x4411218, 0xaa60004, 0x40818c1]

theorem case64 : Verified case64Rows 7 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 344260, A = [2, 9, 11, 15, 16, 22, 26], graph6 = ZHO\Ea_EAD_hoDA__MMG@CAO@oLO?OCGkEAaC@DIH?AP?DB?QOeH?`@bC?KG -/
def case65Rows : Array Nat := #[0x8491c0, 0x409494, 0xa04014a, 0x42102a4, 0x4842222, 0x2508818, 0x182405, 0x102480b, 0x4424405, 0x8025418, 0x1010b42, 0x82814a0, 0x2102a03, 0x1015050, 0x90a380, 0x8284023, 0x8862408, 0x2290380, 0x1190015, 0x4468840, 0x4245060, 0x1928808, 0x9880122, 0x2614011, 0x2642480, 0x5821024, 0xa180118, 0x4418a04]

theorem case65 : Verified case65Rows 18 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 344861, A = [0, 1, 12, 15, 20, 21, 26], graph6 = Z@O[MagWa`?BHPe@?PWOoP@GB_\??oo`?CGFCh?`AA@o?BHO?p`@[G?dO_?g -/
def case66Rows : Array Nat := #[0x88421c0, 0x9010690, 0x4441308, 0x2824a4, 0x408a122, 0x2111058, 0x4224221, 0x242100b, 0x2220415, 0x2088846, 0x10c90a, 0x4213600, 0x90048a4, 0x1404819, 0x2093440, 0x8860610, 0x864822, 0x11181c0, 0x1318005, 0x904218, 0x84e0420, 0x8440948, 0xb02084, 0x5498001, 0x2863002, 0x50043a0, 0xa800854, 0x4309003]

theorem case66 : Verified case66Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 351668, A = [5, 7, 8, 17, 22, 25, 26], graph6 = ZHO\M_ge?FGcsG?D@@\?H@KCACgoOGCEec@AAO@W?s__WHPc@?DOCGWg@H?O -/
def case67Rows : Array Nat := #[0x11092c0, 0x6001894, 0x10814a, 0x10412a4, 0x244322, 0x8110858, 0x8a0425, 0x8a0040b, 0x8011c14, 0x2412019, 0x44441c0, 0x102a122, 0x48410b, 0x4984a00, 0x202b410, 0x494805, 0x4828320, 0x8254840, 0x9a0418, 0x224b040, 0x2242025, 0x15a0090, 0x8a09600, 0x14520c0, 0x6a00809, 0x9184202, 0x9012402, 0x64201a0]

theorem case67 : Verified case67Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 362380, A = [1, 2, 8, 17, 21, 24, 26], graph6 = Z@OXC_JhM_T?SDXOYC?O@GQCECgMC__ag?l?a??yE_`?_DB?B?pa_aG_PY?_ -/
def case68Rows : Array Nat := #[0x2204e80, 0x8407410, 0x8012a48, 0x854a4, 0x2208922, 0x862218, 0x6460104, 0x452109, 0x81042d0, 0x481125, 0x511000b, 0x1121015, 0x6040a0a, 0x41800a6, 0x82810b, 0x44d4010, 0x2828484, 0x8094860, 0x12090e0, 0x122a208, 0x2602d00, 0x89c0011, 0x9082c2, 0x5614020, 0xa8c0c00, 0x1111051, 0x880b440, 0x5220106]

theorem case68 : Verified case68Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 363920, A = [10, 12, 15, 16, 17, 19, 26], graph6 = ZHO\Ma_eAC_dg?O@_kOCbIP?Y`?QCa?HEO@H@I?gEaAs?aAOCb@EAGB?c?SW -/
def case69Rows : Array Nat := #[0x9013c0, 0x1082494, 0x81114a, 0x21202a4, 0x2070222, 0x4204858, 0x428425, 0x45400b, 0x4224805, 0x1408419, 0xa200a42, 0x892520, 0x9046005, 0x529802, 0x20891a0, 0x8846240, 0x9100894, 0x9002158, 0x4289090, 0x8544802, 0x4292009, 0xd40520, 0x22822c0, 0x3208805, 0x4831202, 0x4c04418, 0xb140120, 0x40b9400]

theorem case69 : Verified case69Rows 13 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 367446, A = [6, 8, 9, 16, 17, 22, 26], graph6 = ZHO\I_ge?FWchOOEAOcHAOAk?BcOOG_IOBODG@CgOF?pG?iHE?@SG?i_GEWO -/
def case70Rows : Array Nat := #[0x849a40, 0x2012894, 0x120114a, 0x20842a4, 0xc40322, 0x1009858, 0x8104425, 0x490140a, 0xa008c14, 0x9102019, 0x10521c0, 0x284123, 0x4300a5, 0x4a8602, 0x4430848, 0x4212121, 0x808d402, 0x8947000, 0x6220411, 0x4912808, 0x22a02c0, 0xd48804, 0xa207010, 0x12a0091, 0x6800624, 0x154010a, 0x90cc080, 0x4430340]

theorem case70 : Verified case70Rows 13 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 375389, A = [2, 10, 12, 14, 21, 22, 26], graph6 = ZHO[MagCADc`oDC__kHC`oCGOAGJ?kOOgcP@A@Q_U?HGC?ec@CBAt?@??HWW -/
def case71Rows : Array Nat := #[0x10911c0, 0x811494, 0x810890a, 0x10222a4, 0x2680122, 0x144858, 0x240a421, 0x244400b, 0x844415, 0x2119408, 0x8080b42, 0x3201424, 0x8022a03, 0x4305048, 0x801a1a0, 0x10c4244, 0x4224203, 0xcd1008, 0x42281a0, 0x4128411, 0xc82224, 0x8852810, 0x91200d0, 0x3320102, 0x4c08809, 0x4800ad0, 0xb0d2000, 0x4605404]

theorem case71 : Verified case71Rows 13 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 377015, A = [3, 4, 11, 22, 23, 24, 26], graph6 = ZHOWC_JSdHsOPPs_?COOZaCGc@K_@LK@@?CBI?__EOP_EQg?SHK@GQKGWAOG -/
def case72Rows : Array Nat := #[0xd2c80, 0x4103214, 0x2a0c0a, 0x80422a4, 0x8218122, 0x20a1418, 0x4482b00, 0x5401109, 0x28044d0, 0x181044a, 0x408325, 0x8109045, 0xa048a2, 0x202804b, 0x10d9100, 0x4806c10, 0x2424211, 0x1852024, 0x4324009, 0x904065, 0x34c0802, 0x3441014, 0x83104c0, 0x80a9300, 0x8324280, 0x4312120, 0xa0480c2, 0x5c00818]

theorem case72 : Verified case72Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 388673, A = [1, 6, 7, 8, 9, 25, 26], graph6 = ZHO\G_ge?FWchOOEaCGU@?Ef??gJAGEH@O?JHC@S?O`b?GhaAGC?@cHc?`PO -/
def case73Rows : Array Nat := #[0x1421a40, 0x8122814, 0x420114a, 0x9042a4, 0x1808322, 0x241858, 0x8088425, 0x80c9408, 0x8044c14, 0x8212019, 0x14121c0, 0x6080123, 0x20120a5, 0x845602, 0x10aa108, 0x24140d0, 0x4129600, 0xa54003, 0x41221a0, 0xb048c0, 0x24d000a, 0x14a0224, 0x4b08401, 0x24a2018, 0x6204411, 0x9909800, 0x9450804, 0x60003c2]

theorem case73 : Verified case73Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 393614, A = [3, 4, 7, 10, 15, 22, 26], graph6 = Z@O\M?geAC_lSGi@?[??FI@@Q?WEcSGPP_S_HSC??CJa@K@pGC`_?aL?CGwG -/
def case74Rows : Array Nat := #[0x30822c0, 0x1121490, 0x312148, 0x8821224, 0x8012322, 0x1280858, 0x64425, 0x8244803, 0x5005814, 0x340419, 0x8880a42, 0x1125a0, 0x244810a, 0x4808815, 0x9881c0, 0x9227000, 0x20e0814, 0x441804a, 0x50112c0, 0x4414421, 0x2404a06, 0x24082a4, 0x8ba1000, 0x3406408, 0x848123, 0x4b11001, 0xa0e2100, 0x4408498]

theorem case74 : Verified case74Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 394638, A = [4, 6, 12, 20, 23, 25, 26], graph6 = ZHOWC_J@Ec?JhHscTAAM@oK?j?GoGo?CK?WSh`??@AB__d@?GOhGU?Oi?CIO -/
def case75Rows : Array Nat := #[0x217480, 0x401a414, 0x222500a, 0x40424a4, 0x8064122, 0xa09218, 0x822a500, 0x2028909, 0x14110d0, 0x2116820, 0x210084b, 0xa41680, 0x8080925, 0x140024b, 0x4808215, 0x1440e2, 0x860303, 0x1900d4, 0x1098818, 0x6461000, 0x9428600, 0x4400865, 0xb82100, 0x9414820, 0x6942100, 0x9080684, 0x928400a, 0x6901050]

theorem case75 : Verified case75Rows 9 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 395388, A = [12, 13, 18, 19, 24, 25, 26], graph6 = Z@OGI_geEGGU?]IR[OCF?@PGj??_O~G??WAo?EBWCEEKAA@cgA@DGGEO__c_ -/
def case76Rows : Array Nat := #[0x508c600, 0x884c90, 0x8a6108, 0x3140284, 0x122322, 0x6090450, 0x142c820, 0x3b00a, 0x3009814, 0xa01819, 0x243023, 0x4012342, 0x8500780, 0x8400c94, 0x2110047, 0x9401c1, 0x12448a0, 0x42400d4, 0x8438408, 0x8600027, 0x420d018, 0x21b0600, 0x28c3040, 0x5408206, 0x8810149, 0x8604128, 0x8920821, 0x70c3000]

theorem case76 : Verified case76Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 399925, A = [3, 6, 8, 10, 11, 21, 26], graph6 = ZHO\M_ge?Ag?s??{C@wHS?A_YCGGIS@OKASWO?O\O?c_kD@h@ACAOGggAA_g -/
def case77Rows : Array Nat := #[0x14812c0, 0x4201894, 0x140414a, 0x80212a4, 0x2420322, 0x1848058, 0x8122025, 0x280240b, 0x888a014, 0x4102419, 0x809c280, 0x9164002, 0x1c00b, 0x2443c0, 0x2803c04, 0x4501520, 0x1961400, 0x4090858, 0x2492820, 0x260501, 0x2218a40, 0x9582002, 0xa48015, 0x44141a0, 0x2210825, 0x5144090, 0xa828202, 0x4200d48]

theorem case77 : Verified case77Rows 7 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 400388, A = [0, 3, 4, 6, 11, 20, 22], graph6 = ZHOXM_gE?D?c?te?s_A@A_cDOIi?y@OGO@_a`AcWAPaOe?@?VG??_Dpg?HCo -/
def case78Rows : Array Nat := #[0x8a16080, 0x4068094, 0x8414a, 0x80222a4, 0x8082322, 0xa04858, 0xa011424, 0x150100b, 0x908c14, 0x1851018, 0x1660140, 0x90c1120, 0x222ac0, 0x4049019, 0x1520025, 0x2612102, 0x40a8241, 0x201540a, 0x2102e02, 0x2610814, 0xc244180, 0x189421, 0x888c480, 0x6400321, 0x6004e80, 0x18e8040, 0x1912002, 0x500859]

theorem case78 : Verified case78Rows 23 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 403993, A = [9, 15, 17, 19, 21, 22, 26], graph6 = ZHoWC_JSc@cOPPh_GW?oV@BGH@G_?LC?U_qa@BGa@AS?COiAT?BHa?_y?_?g -/
def case79Rows : Array Nat := #[0x4182490, 0x4405214, 0x218280a, 0x40482a4, 0x1028123, 0x2213018, 0x2086b00, 0x1025109, 0xd004d0, 0x910044a, 0x2218301, 0x5211044, 0x9088a2, 0x428065, 0x3180c2, 0x8007418, 0x4a4c20, 0x8852090, 0x27a0008, 0x8850045, 0x45305, 0x8844c20, 0x9052102, 0x52a1100, 0x2c00a90, 0x5040464, 0xa80080b, 0x46a8200]

theorem case79 : Verified case79Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 409801, A = [4, 10, 18, 22, 23, 24, 26], graph6 = ZHO\I?ge?FgchOcA?COOAO_W?UYc@_s@BCGD?KAhAJ?oK?gcPE?HCK@??wIG -/
def case80Rows : Array Nat := #[0x1903240, 0x150894, 0x240114a, 0x10c2224, 0x8088322, 0x2101858, 0xd0425, 0x1c01402, 0xa04c14, 0x2220419, 0x81023c0, 0x5420122, 0x40240a5, 0x4418409, 0x24d1100, 0x3062010, 0x1226042, 0x919a00, 0x820c04a, 0x4904058, 0x2a0423, 0x4550300, 0x8206884, 0xa0a0181, 0x8018889, 0x480c224, 0xa283800, 0x5c40410]

theorem case80 : Verified case80Rows 26 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 409834, A = [14, 17, 19, 22, 23, 25, 26], graph6 = ZHOHI__e?FwcaWoABO`IbD?O_IGEgGpAFCG@?GIggE?_Qp???DJiO?CwS@?O -/
def case81Rows : Array Nat := #[0x6103a00, 0x4102894, 0x202814a, 0x494284, 0x2085222, 0x518850, 0x4844424, 0x204940a, 0x4281c04, 0x848419, 0x1223c0, 0x844123, 0xc20191, 0x498403, 0x8208858, 0x10062a4, 0x4a22028, 0x9051404, 0x2a0ac0, 0x8142118, 0x1280423, 0x2554100, 0x9203028, 0x9011a40, 0x6d28000, 0x9200095, 0x9010143, 0x6ca4000]

theorem case81 : Verified case81Rows 16 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 412561, A = [0, 6, 7, 8, 19, 24, 26], graph6 = ZHOHI_ge?FWchOa?AOwJADAROGOEgOOCKcH@OKGGC?qcBg@OCM?e??I_?Oqg -/
def case82Rows : Array Nat := #[0xa023a00, 0x1220894, 0x90114a, 0x2034284, 0x2082322, 0x119850, 0x8444424, 0x804940a, 0x8208c14, 0x1a40019, 0x9301c0, 0x844123, 0x40840a5, 0x91c011, 0x1203848, 0x14221a0, 0x1442428, 0x408840b, 0x4090ac0, 0x8561010, 0x2282424, 0x4504302, 0x2a98040, 0x4402e04, 0xa01c202, 0x5500019, 0xaa61000, 0x50801c1]

theorem case82 : Verified case82Rows 17 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 412594, A = [0, 3, 6, 8, 19, 24, 26], graph6 = ZHOHI_ge?FWchOa?AOwJADAROGOEgOOCKcH@OKGGC?qcBg@OCM?aO?I_?Oqg -/
def case83Rows : Array Nat := #[0xa023a00, 0x1220894, 0x90114a, 0x8034284, 0x2082322, 0x119850, 0x8444424, 0x204940a, 0x8208c14, 0x1a40019, 0x9301c0, 0x844123, 0x40840a5, 0x91c011, 0x1203848, 0x14221a0, 0x1442428, 0x408840b, 0x4090ac0, 0x8561010, 0x2282424, 0x4504302, 0x2a98040, 0x4402e04, 0xa01c202, 0x5500091, 0xaa61000, 0x5080149]

theorem case83 : Verified case83Rows 17 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 412767, A = [4, 9, 11, 20, 23, 25, 26], graph6 = ZHO[M_gcAC_lsGi@?]??Dh?CGIkOOaH_?Q@JGO@qCg_cOAg?WAB@?w_a@IAO -/
def case84Rows : Array Nat := #[0x532c0, 0x481494, 0xa1210a, 0x41012a4, 0x8062122, 0x2090858, 0xd04421, 0x120480b, 0x1085814, 0x8484409, 0x4060a42, 0x84025a0, 0x202810b, 0x6100815, 0x20283c0, 0x4c55000, 0x1128025, 0xa15410, 0x2308411, 0xb00322, 0x80d2048, 0x44e0084, 0x1208a42, 0x90a8044, 0x6c10180, 0x9047020, 0x920a408, 0x6900a10]

theorem case84 : Verified case84Rows 5 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 418035, A = [2, 4, 12, 15, 18, 24, 26], graph6 = Z@O\MagC?@ChoDAsIPC?J@W_YGKGQA?_mCW?I?IZ??pA@OB?{?@?@Ha_CGKg -/
def case85Rows : Array Nat := #[0x1491c0, 0x485090, 0x8600948, 0x8242a4, 0x8222122, 0x150858, 0x1026025, 0x101280b, 0x5010415, 0x1183008, 0x964900, 0x20094a4, 0x8810a03, 0x40482d0, 0x220844a, 0x8486801, 0x6211a0, 0x2090458, 0xa082421, 0x4268202, 0x4600621, 0x994014, 0x2918006, 0x5601408, 0xa8003c0, 0x5464800, 0xa982100, 0x5049014]

theorem case85 : Verified case85Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 418723, A = [1, 3, 12, 18, 21, 22, 25], graph6 = Z@O[MagWa`?BHPe@?POo@OhCDod??GCUeCWOG?RGUG???LTAPGc?K?P{_A@G -/
def case86Rows : Array Nat := #[0x41421c0, 0xc010690, 0x4241308, 0x800a4a4, 0x140a122, 0x4121058, 0x494221, 0x142100b, 0x2030415, 0x2120846, 0x18490a, 0x1413600, 0x80848a4, 0xa80819, 0x1829440, 0x4194018, 0xa08942, 0x2443a0, 0x98a0005, 0x204b440, 0xa08621, 0x9132004, 0xc8008d0, 0x2556000, 0x2244890, 0xd880300, 0x2408027, 0x264100a]

theorem case86 : Verified case86Rows 8 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 421037, A = [1, 3, 10, 13, 21, 22, 26], graph6 = ZHoOE_JCdHsO@Gh_B?O@b?qGW?MCCiGGg`QC@@GGOcQGAw_GG?f__GW`_b?G -/
def case87Rows : Array Nat := #[0x2042c90, 0x88c0094, 0x1102c0a, 0x80242a4, 0x4424103, 0x4283408, 0x2052b00, 0x11010b, 0x10094d0, 0xd08448, 0x8010325, 0x4a80045, 0xd44120, 0x8808065, 0x2219018, 0x40c6300, 0x44244c0, 0x9d0018, 0x1029043, 0x2428822, 0x2221284, 0x9104820, 0x9091210, 0x1023a02, 0x2e40104, 0x5184041, 0xa018830, 0x460240a]

theorem case87 : Verified case87Rows 19 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 425809, A = [1, 3, 11, 14, 20, 24, 26], graph6 = Z@O\I_?e?Foc_OsG?UPQJWD?GJBGcAcGGGIGhOH??AFoC?[IG_A@AE@_W@`_ -/
def case88Rows : Array Nat := #[0xa03a40, 0x80d2090, 0x1258048, 0x80822a4, 0x1128222, 0x2240858, 0x4084425, 0x420940a, 0x1806c00, 0x54419, 0x21203c0, 0x8098121, 0x1164081, 0x42810b, 0x8209340, 0x2006894, 0x6100a06, 0x4283410, 0xc01226, 0xc2084a, 0x8c11410, 0x4240a5, 0x53c2000, 0x61c0101, 0xa401114, 0x1818420, 0x8c300c0, 0x510480a]

theorem case88 : Verified case88Rows 7 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 425809, A = [1, 3, 11, 14, 20, 25, 26], graph6 = Z@O\I_?e?Foc_OsG?UPQJWD?GJBGcAcGGGIGhOH??AFoC?[IG_A@AE@_W@`_ -/
def case89Rows : Array Nat := #[0xa03a40, 0x80d2090, 0x1258048, 0x80822a4, 0x1128222, 0x2240858, 0x4084425, 0x420940a, 0x1806c00, 0x54419, 0x21203c0, 0x8098121, 0x1164081, 0x42810b, 0x8209340, 0x2006894, 0x6100a06, 0x4283410, 0xc01226, 0xc2084a, 0x8c11410, 0x4240a5, 0x53c2000, 0x61c0101, 0x2401114, 0x9818420, 0x8c300c0, 0x610480a]

theorem case89 : Verified case89Rows 7 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 432717, A = [2, 5, 11, 21, 22, 24, 26], graph6 = ZHO[M_geAC_DsGi@?[?GFI_D?SgAgOcAMc?a?QaW?TC?kG`OcC@E@?IoDAGG -/
def case90Rows : Array Nat := #[0x41032c0, 0x1021494, 0x811210a, 0x20812a4, 0x2012322, 0x8908058, 0x1094421, 0xa4400b, 0x4805814, 0x1060419, 0x4600a42, 0xa062500, 0x60810b, 0x888815, 0x5281c0, 0x5017020, 0x268054, 0x894a02, 0x590a80, 0x4262048, 0x2244025, 0x8191480, 0xa845400, 0x14221a0, 0xa808242, 0x5500818, 0xa088501, 0x5600824]

theorem case90 : Verified case90Rows 2 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 432947, A = [1, 9, 14, 19, 20, 24, 26], graph6 = ZHO[M_geAC_lsGi@?[?GVG_@?SgOTOB?oC@?G_@wAcPAOGhh??`cIAG@?aBG -/
def case91Rows : Array Nat := #[0x30032c0, 0x8021494, 0x121210a, 0x28012a4, 0x4042322, 0x1108858, 0xa14421, 0x48480b, 0x2085814, 0x8420419, 0x2048a42, 0x40225a0, 0x44810b, 0x908815, 0x80681c0, 0x4087420, 0x24e0044, 0xa14a02, 0x1215410, 0x8a18180, 0xa602020, 0x41e0044, 0x4911280, 0x14a2048, 0x8840025, 0x4110509, 0xa608810, 0x5184202]

theorem case91 : Verified case91Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 445116, A = [4, 7, 8, 12, 18, 21, 22], graph6 = ZHO\I?_a?Fwch??_r@HAiS?AC_Y_a?O[S`?e?_EG?iPAO?h@[GDeWO?G@OAg -/
def case92Rows : Array Nat := #[0x2025a40, 0x4050894, 0x10914a, 0x2854024, 0xa084222, 0x1021858, 0xa02425, 0xb108402, 0xb020c04, 0x1448411, 0x40843c0, 0x488123, 0xc082025, 0x244d040, 0x1102419, 0x222a84, 0x6a000a, 0x918121, 0x818220a, 0x851c10, 0x664084, 0xd118040, 0x8912a00, 0x54a0048, 0xa043a0, 0x4002199, 0x2a01402, 0x641190]

theorem case92 : Verified case92Rows 8 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 447035, A = [6, 8, 11, 17, 18, 25, 26], graph6 = ZG?\I?ge?Fw_hOcGCIgSDKBD?J?AaU`?_c?FAo@?_K@__DIOKCBeO?Gh@G@_ -/
def case93Rows : Array Nat := #[0x2083a40, 0x50a0884, 0x115142, 0x2492220, 0x6208320, 0x901858, 0x8208425, 0x2245402, 0x9082414, 0x1044419, 0x40303c0, 0x8414023, 0x4280a5, 0x4064109, 0x80aa84, 0x1095050, 0x848c0c, 0x8303402, 0x8112280, 0x90810b, 0x24e0024, 0xc200d0, 0x5301808, 0x5294020, 0x2c08302, 0x9100099, 0x8c02412, 0x6060940]

theorem case93 : Verified case93Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 452073, A = [0, 9, 12, 16, 19, 25, 26], graph6 = Z?O[M_gWad[_AA?\RA??FPGCj?V??_IOEOqCM_Q??HB_?tGHO_A?AP`aS?P_ -/
def case94Rows : Array Nat := #[0x81448c0, 0x50e90, 0x1260b00, 0x43044a0, 0x225122, 0x1090858, 0x4220621, 0x10a200b, 0x4112414, 0x8106046, 0x208114a, 0xc02027, 0x9908410, 0x2208b80, 0xc08219, 0x77000, 0x8a08122, 0x21080d4, 0x6088007, 0x8c404a0, 0x421309, 0x41205c, 0x5384800, 0x6095800, 0x24010a4, 0x9862400, 0x8c40148, 0x6091201]

theorem case94 : Verified case94Rows 1 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 452528, A = [4, 8, 12, 16, 22, 24, 26], graph6 = ZHO\I__e?FwchOc?@OgFAP?QO_gOCiGQC@ohGBA_?_ig@U??d?`IOOAq??Eg -/
def case95Rows : Array Nat := #[0x4023a40, 0x890894, 0x220114a, 0x40222a4, 0xa044222, 0x91858, 0x100c425, 0x210940a, 0x8128c04, 0x1500419, 0xa803c0, 0x1204123, 0x88400a5, 0x209c009, 0x922850, 0xc421c0, 0x8322022, 0x454109, 0x12a9010, 0x542422, 0x4094380, 0x4450c04, 0xa2a8200, 0x500d402, 0xa840a40, 0x5402094, 0xab00009, 0x5411110]

theorem case95 : Verified case95Rows 18 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 465296, A = [0, 1, 3, 6, 20, 25, 26], graph6 = ZHOHG_gEAC_lt?AocAg`PhOEJ?aE_c_IC?qHP?DLOO?oEGA?ABP@WGA_?oPO -/
def case96Rows : Array Nat := #[0x8cb1000, 0x8241414, 0x41414a, 0x8089284, 0x422322, 0x2211850, 0x8062424, 0x2072808, 0x2908814, 0x944418, 0x1408a42, 0x40845a0, 0x410202b, 0x8850d0, 0x202aa04, 0x254508, 0x11080a5, 0x12040d1, 0x40882c2, 0x1142809, 0x8291300, 0xd28022, 0x6200415, 0x1202301, 0x68b0400, 0x94041a0, 0x9441800, 0x610004b]

theorem case96 : Verified case96Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 465296, A = [1, 3, 6, 20, 23, 25, 26], graph6 = ZHOHG_gEAC_lt?AocAg`PhOEJ?aE_c_IC?qHP?DLOO?oEGA?ABP@WGA_?oPO -/
def case97Rows : Array Nat := #[0xcb1000, 0x8241414, 0x41414a, 0x8089284, 0x422322, 0x2211850, 0x8062424, 0x2072808, 0x2908814, 0x944418, 0x1408a42, 0x40845a0, 0x410202b, 0x8850d0, 0x202aa04, 0x254508, 0x11080a5, 0x12040d1, 0x40882c2, 0x1142809, 0x8291300, 0xd28022, 0x6200415, 0x9202301, 0x68b0400, 0x94041a0, 0x9441800, 0x690004a]

theorem case97 : Verified case97Rows 6 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 467422, A = [3, 4, 13, 16, 17, 21, 23], graph6 = ZHOLAageAC?lt??ocAg`P`ODEO?s@CA?kcH@OD?GSC_oHC@GEaO@GOd_C@t? -/
def case98Rows : Array Nat := #[0x891340, 0x221494, 0x110414a, 0x8049284, 0x8440322, 0x2131810, 0x462405, 0x89280a, 0x6008815, 0x1224019, 0x1908842, 0x2045a0, 0x140202b, 0xa1050c0, 0x84aa04, 0x494508, 0xd0080a1, 0xc080262, 0x6084058, 0x1168081, 0x4282424, 0xa500a02, 0x4a09050, 0xa404481, 0x2091604, 0x1a42120, 0x570100, 0xa32018]

theorem case98 : Verified case98Rows 0 := by
  apply verified_of_counts
  all_goals decide +kernel

/- Source line 474724, A = [9, 11, 12, 17, 22, 25, 26], graph6 = ZHO\I_ge?FWchO?EaCGEHPEG?_XAII_AGcG??CcWU@BY?Gc?gAda?CWp@CQ? -/
def case99Rows : Array Nat := #[0x6801a40, 0x890894, 0x14114a, 0x8842a4, 0x6400322, 0x111858, 0x1408425, 0x44940a, 0x1024c14, 0x8212019, 0x41121c0, 0x8048123, 0x82020a5, 0x8c5600, 0x441a108, 0x22248c0, 0x1024622, 0x88d8100, 0x5022884, 0x262200a, 0x2e00424, 0x5189200, 0x81840d0, 0x112200b, 0x2a50140, 0x9188011, 0x8244411, 0x6421a00]

theorem case99 : Verified case99Rows 21 := by
  apply verified_of_counts
  all_goals decide +kernel

theorem all_certified :
  Verified case01Rows 11 ∧
  Verified case02Rows 21 ∧
  Verified case03Rows 6 ∧
  Verified case04Rows 4 ∧
  Verified case05Rows 5 ∧
  Verified case06Rows 5 ∧
  Verified case07Rows 1 ∧
  Verified case08Rows 4 ∧
  Verified case09Rows 0 ∧
  Verified case10Rows 21 ∧
  Verified case11Rows 12 ∧
  Verified case12Rows 4 ∧
  Verified case13Rows 11 ∧
  Verified case14Rows 3 ∧
  Verified case15Rows 6 ∧
  Verified case16Rows 19 ∧
  Verified case17Rows 1 ∧
  Verified case18Rows 25 ∧
  Verified case19Rows 0 ∧
  Verified case20Rows 20 ∧
  Verified case21Rows 21 ∧
  Verified case22Rows 21 ∧
  Verified case23Rows 0 ∧
  Verified case24Rows 2 ∧
  Verified case25Rows 1 ∧
  Verified case26Rows 11 ∧
  Verified case27Rows 15 ∧
  Verified case28Rows 1 ∧
  Verified case29Rows 8 ∧
  Verified case30Rows 1 ∧
  Verified case31Rows 17 ∧
  Verified case32Rows 13 ∧
  Verified case33Rows 5 ∧
  Verified case34Rows 20 ∧
  Verified case35Rows 2 ∧
  Verified case36Rows 19 ∧
  Verified case37Rows 2 ∧
  Verified case38Rows 6 ∧
  Verified case39Rows 19 ∧
  Verified case40Rows 9 ∧
  Verified case41Rows 10 ∧
  Verified case42Rows 16 ∧
  Verified case43Rows 2 ∧
  Verified case44Rows 0 ∧
  Verified case45Rows 6 ∧
  Verified case46Rows 0 ∧
  Verified case47Rows 23 ∧
  Verified case48Rows 18 ∧
  Verified case49Rows 1 ∧
  Verified case50Rows 0 ∧
  Verified case51Rows 0 ∧
  Verified case52Rows 13 ∧
  Verified case53Rows 1 ∧
  Verified case54Rows 22 ∧
  Verified case55Rows 9 ∧
  Verified case56Rows 12 ∧
  Verified case57Rows 5 ∧
  Verified case58Rows 14 ∧
  Verified case59Rows 11 ∧
  Verified case60Rows 6 ∧
  Verified case61Rows 4 ∧
  Verified case62Rows 20 ∧
  Verified case63Rows 20 ∧
  Verified case64Rows 7 ∧
  Verified case65Rows 18 ∧
  Verified case66Rows 1 ∧
  Verified case67Rows 21 ∧
  Verified case68Rows 1 ∧
  Verified case69Rows 13 ∧
  Verified case70Rows 13 ∧
  Verified case71Rows 13 ∧
  Verified case72Rows 1 ∧
  Verified case73Rows 2 ∧
  Verified case74Rows 5 ∧
  Verified case75Rows 9 ∧
  Verified case76Rows 2 ∧
  Verified case77Rows 7 ∧
  Verified case78Rows 23 ∧
  Verified case79Rows 0 ∧
  Verified case80Rows 26 ∧
  Verified case81Rows 16 ∧
  Verified case82Rows 17 ∧
  Verified case83Rows 17 ∧
  Verified case84Rows 5 ∧
  Verified case85Rows 2 ∧
  Verified case86Rows 8 ∧
  Verified case87Rows 19 ∧
  Verified case88Rows 7 ∧
  Verified case89Rows 7 ∧
  Verified case90Rows 2 ∧
  Verified case91Rows 0 ∧
  Verified case92Rows 8 ∧
  Verified case93Rows 0 ∧
  Verified case94Rows 1 ∧
  Verified case95Rows 18 ∧
  Verified case96Rows 6 ∧
  Verified case97Rows 6 ∧
  Verified case98Rows 0 ∧
  Verified case99Rows 21 :=
  ⟨case01,
    case02,
    case03,
    case04,
    case05,
    case06,
    case07,
    case08,
    case09,
    case10,
    case11,
    case12,
    case13,
    case14,
    case15,
    case16,
    case17,
    case18,
    case19,
    case20,
    case21,
    case22,
    case23,
    case24,
    case25,
    case26,
    case27,
    case28,
    case29,
    case30,
    case31,
    case32,
    case33,
    case34,
    case35,
    case36,
    case37,
    case38,
    case39,
    case40,
    case41,
    case42,
    case43,
    case44,
    case45,
    case46,
    case47,
    case48,
    case49,
    case50,
    case51,
    case52,
    case53,
    case54,
    case55,
    case56,
    case57,
    case58,
    case59,
    case60,
    case61,
    case62,
    case63,
    case64,
    case65,
    case66,
    case67,
    case68,
    case69,
    case70,
    case71,
    case72,
    case73,
    case74,
    case75,
    case76,
    case77,
    case78,
    case79,
    case80,
    case81,
    case82,
    case83,
    case84,
    case85,
    case86,
    case87,
    case88,
    case89,
    case90,
    case91,
    case92,
    case93,
    case94,
    case95,
    case96,
    case97,
    case98,
    case99⟩

#print axioms all_certified

end Catalogue99
