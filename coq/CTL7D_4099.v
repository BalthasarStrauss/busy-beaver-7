(* CTL7D_4099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4099) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_---1RA_1LA0LE_1LD0RF_1RG0RC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_---1LA_1RA0RE_1RD0LF_1LG0LC_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0RA0LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0LA0RF_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_02 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_0LE0RA_1RF1LG_0RD---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_0RE0LA_1LF1RG_0LD---_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RE1LC_1RF0RE_0RA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LE1RC_1LF0LE_0LA0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_04 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RG_1RE0LA_1RF1LE_0RA1LC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD1LG_1LE0RA_1LF1RE_0LA1RC_0LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_05 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RG_1LE1LC_0RF1RE_---0LA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LG_1RE1RC_0LF1LE_---0RA_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_06 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LD0RD_1RG1LE_0LF1LA_0RC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RD0LD_1LG1RE_0RF1RA_0LC0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD---_0RE0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RE_1LC1LA_0RD0LF_1LG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA1LE_1RC1RA_0LD0RF_1RG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0LG1LE_0LA0LF_---1RE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LC_0RG1RE_0RA0RF_---1LE_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RD0LC_1RF0RC_1RB1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LD0RC_1LF0LC_1LB1LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_0RB1LC_1RF0LC_0LG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_0LB1RC_1LF0RC_0RG1RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4099_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LB_1LA0LD_1RF1RB_1RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1RB_1RA0RD_1LF1LB_1LB1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_0LC0LE_0RA0LF_0LA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_0RC0RE_0LA0RF_0RA1RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4099_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_0LC1LG_0RB1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_0RC1RG_0LB1LB_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4099_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_0LE1LE_1LF1LD_1LA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LF_0RE1RE_1RF1RD_1RA0LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RA_1LA1LE_0LF1RF_---0LA_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1LA_1RA1RE_0RF1LF_---0RA_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA1RE_1RF0LA_0RD0LD_0RG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA1LE_1LF0RA_0LD0RD_0LG0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_19 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_0LA1RF_1RG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_0RA1LF_1LG0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_20 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RA_---1LE_1LC0LF_1LE0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LA_---1RE_1RC0RF_1RE0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LF_---1RE_1RA0LC_1RG1LC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RF_---1LE_1LA0RC_1LG1RC_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_0LF0LA_0RC---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_0RF0RA_0LC---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_23 : ~halts (TM_from_str "1RB1LE_0LB1RC_1RD0RF_1LA0RE_0RG0LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1LD0LF_1RA0LE_0LG0RF_1LA0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4099_24 : ~halts (TM_from_str "1RB1LE_0LC---_1RB1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LB1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
