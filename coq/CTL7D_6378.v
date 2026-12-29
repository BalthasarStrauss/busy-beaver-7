(* CTL7D_6378.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6378) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_00 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_1LF0LG_1RC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_1RF0RG_1LC0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_01 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1LA_1LB0LE_0RF1LG_0RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1RA_1RB0RE_0LF1RG_0LB1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0LB1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0RB1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_03 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RA0LD_1LE0RE_1LB0RE_---1LC_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_0LA0RD_1RE0LE_1RB0LE_---1RC_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LC_1LE0LF_0RF1RC_0LC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RC_1RE0RF_0LF1LC_0RC0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6378_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE0LD_0LB0LB_0RF0RB_1LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE0RD_0RB0RB_0LF0LB_1RD0LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6378_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RE_1RB0LE_0LD1LF_0RA1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD0LE_1LB0RE_0RD1RF_0LA1RB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
