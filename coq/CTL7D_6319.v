(* CTL7D_6319.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6319) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6319_00 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD---_0LD1RA_1LF1LA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD---_0RD1LA_1RF1RA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6319_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RA1LD_1LE0LC_1LF0RG_1RF1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0LA1RD_1RE0RC_1RF0LG_1LF1LE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6319_02 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RE1LD_1LB0LD_1LF0RE_0RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LE1RD_1RB0RD_1RF0LE_0LG---_1RD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6319_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RF0LD_0RD1LE_1RB0LC_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LF0RD_0LD1RE_1LB0RC_0LB1LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6319_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LB0LD_1RD1RA_1LF1RA_1LB0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RB0RD_1LD1LA_1RF1LA_1RB0LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
