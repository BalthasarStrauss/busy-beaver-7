(* CTL7D_6396.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6396) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_00 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1LF_0RA0LE_0LE1RA_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1RF_0LA0RE_0RE1LA_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6396_02 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD0RA_0LE1LG_1RA0LF_0RC1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1RD0LA_0RE1RG_1LA0RF_0LC1RC_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_03 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_0RG1LF_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_0LG1RF_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_04 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LD1LA_1RG1LF_0RB0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RD1RA_1LG1RF_0LB0LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_05 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RC_1LE1LF_1LG1LA_---1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LC_1RE1RF_1RG1RA_---1RE_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_06 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LG1RA_0RE---_1LF0LA_0LC0RB_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RG1LA_0LE---_1RF0RA_0RC0LB_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA1LC_0RG1RE_1LE1LB_1RB0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA1RC_0LG1LE_1RE1RB_1LB0RB_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_09 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD---_0LD1RE_1RB0LF_0RB1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD---_0RD1LE_1LB0RF_0LB1RG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_10 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD---_0LD1RA_1LF0RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD---_0RD1LA_1RF0LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_11 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0LD_0RA0LB_1LD1RF_1RE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0RD_0LA0RB_1RD1LF_1LE1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6396_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LC1LG_1LF0LE_---0RB_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RC1RG_1RF0RE_---0LB_0RC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_13 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0LG_0RE0RB_1RF1LC_1LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD0RG_0LE0LB_1LF1RC_1RA---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_14 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LC0LD_1RE0LG_1RA0LD_---0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RC0RD_1LE0RG_1LA0RD_---0LG_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_15 : ~halts (TM_from_str "1RB1RF_0RC0RB_0RD1LF_1LE---_0LE1RA_1LG0RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0LD1RF_1RE---_0RE1LA_1RG0LF_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_16 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0RF_1LE0RD_1LG1RC_---1RE_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD0LF_1RE0LD_1RG1LC_---1LE_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_17 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE1LD_1RE---_1LB0RA_1RE0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE1RD_1LE---_1RB0LA_1LE0LG_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC0RA_0RB1LD_1RE0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC0LA_0LB1RD_1LE0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6396_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE0LD_0LC0RD_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE0RD_0RC0LD_0LB1LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_20 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_0LF1LE_0RB1LD_0RB1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_0RF1RE_0LB1RD_0LB1LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6396_21 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD0RA_1LF0RE_1LD0RB_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD0LA_1RF0LE_1RD0LB_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
