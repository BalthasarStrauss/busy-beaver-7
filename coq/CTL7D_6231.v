(* CTL7D_6231.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1LD_0LE1LA_1RC0LB_1RG1RC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LF1RD_0RE1RA_1LC0RB_1LG1LC_0RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_01 : ~halts (TM_from_str "1RB---_0RC---_1LD1RF_0LE0LD_0RB1LF_1RC0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1RD1LF_0RE0RD_0LB1RF_1LC0LG_0LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LD0LE_0LF0LA_0LF1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RD0RE_0RF0RA_0RF1LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0RF_0LE1RF_1RC1LA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0LF_0RE1LF_1LC1RA_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RB_0LE0RB_1LG1LF_1RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LB_0RE0LB_1RG1RF_1LG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RF_1LE0RF_1LC0LA_0RB1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LF_1RE0LF_1RC0RA_0LB1LF_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_07 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_1LE1LG_1LC1LF_0LF1RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_1RE1RG_1RC1RF_0RF1LA_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RC_0RB1LE_0LF0LD_0LG0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LC_0LB1RE_0RF0RD_0RG0RA_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_09 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RE_1LE0RA_0LF0RG_1LC0LC_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD0LE_1RE0LA_0RF0LG_1RC0RC_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_10 : ~halts (TM_from_str "1RB---_0RC1RC_0RD1LC_1LE0RC_0LF0RA_1LG0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD1RC_1RE0LC_0RF0LA_1RG0LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_11 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_1LE1RD_0RG1LF_0LE0RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_1RE1LD_0LG1RF_0RE0LB_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_12 : ~halts (TM_from_str "1RB---_1LB1RC_1LG0RD_0RE0RD_1LF1LE_1LC0RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RG0LD_0LE0LD_1RF1RE_1RC0LA_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1RB_0LE1LE_0RF1RG_0LB1RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1LB_0RE1RE_0LF1LG_0RB1LA_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RD_0RE0RB_1LE0RF_0LG0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LD_0LE0LB_1RE0LF_0RG0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_15 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB1LD_1LF0RG_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB1RD_1RF0LG_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1RD_0RB0RD_1LF1LB_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1LD_0LB0LD_1RF1RB_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_17 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RF0LE_0RD0LD_1RB0LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0LF0RE_0LD0RD_1LB0RG_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6231_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LG_1LE1RB_1LF0LE_1LC1RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RG_1RE1LB_1RF0RE_1RC1LB_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_19 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LE_1LD0RC_0LE1RA_0RG0RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RE_1RD0LC_0RE1LA_0LG0LF_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_20 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RA_0RC0LE_1RA0LF_1RG0LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LA_0LC0RE_1LA0RF_1LG0RD_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_21 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_1LF1LE_0LG0LA_0LD0RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_1RF1RE_0RG0RA_0RD0LB_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_22 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG0LD_1LA0RD_0RF---_0RB0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG0RD_1RA0LD_0LF---_0LB0LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_0RE0RD_0RB0LF_1LA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_0LE0LD_0LB0RF_1RA0LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6231_24 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
