(* CTL7D_5946.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5946) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_00 : ~halts (TM_from_str "1RB---_0LC0LE_0LF1RD_1LD0RE_0LD1LB_1RF0RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0RF1LD_1RD0LE_0RD1RB_1LF0LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0LB0RA_0RG1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0RB0LA_0LG1RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_02 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0RD_1RC1RE_0RG0RB_0LB1RE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RE0LD_1LC1LE_0LG0LB_0RB1LE_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_03 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1LA0RF_0RG1LD_1RE0LB_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1RA0LF_0LG1RD_1LE0RB_0LD0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC1RA_0RB1LF_1LB0LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC1LA_0LB1RF_1RB0RG_0RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_05 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RF_1LE0RB_0LE1RA_1LG0LD_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LF_1RE0LB_0RE1LA_1RG0RD_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RB_0LE1LG_1LF1RA_0LD1RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LB_0RE1RG_1RF1LA_0RD1LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RB_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LB_1RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD---_0LE0RG_0LE1RA_1LF0RD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD---_0RE0LG_0RE1LA_1RF0LD_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD---_1LE1LD_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD---_1RE1RD_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RB_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LB_0LB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5946_11 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RA_0LE1RB_1LD1RF_1RE0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LA_0RE1LB_1RD1LF_1LE0RG_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_1LC1RE_0RD1RE_1LD0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RB0LD_1RC1LE_0LD1LE_1RD0RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5946_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LG_1LE1RD_0RF1LC_1RF0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RG_1RE1LD_0LF1RC_1LF0LG_0LA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RE_0LB1LE_0LF1RG_0LG0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LE_0RB1RE_0RF1LG_0RG0LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_15 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1RB0RA_1LF0LE_1RD1LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1LB0LA_1RF0RE_1LD1RG_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_16 : ~halts (TM_from_str "1RB---_1LB0RC_0LA0RD_0RE1LF_0RF1RE_1LG0LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RA0LD_0LE1RF_0LF1LE_1RG0RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_17 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RC_1LE0LG_1LF0LD_0LB0LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0LC_1RE0RG_1RF0RD_0RB0RE_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_18 : ~halts (TM_from_str "1RB---_1LC0RB_0RE1LD_1RE0LG_1LF0RC_0LA---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LE1RD_1LE0RG_1RF0LC_0RA---_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_19 : ~halts (TM_from_str "1RB---_1LC0RB_1LD0LC_1LE0LA_0RF1RB_0LG1RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD0RC_1RE0RA_0LF1LB_0RG1LG_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_20 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_1LE0RA_1LF1RB_0RE1LD_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_1RE0LA_1RF1LB_0LE1RD_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_21 : ~halts (TM_from_str "1RB---_1LC0RC_1LF1RD_1LG0RE_0RB0RF_1LC0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RF1LD_1RG0LE_0LB0LF_1RC0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5946_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_0RE1RC_0LF0RA_1RG0LE_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_0LE1LC_0RF0LA_1LG0RE_1RF1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_23 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_0RE0LC_0LF0RA_1RA1LE_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_0LE0RC_0RF0LA_1LA1RE_0RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5946_24 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RC_1LE0LD_0LF0RF_1LG1LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0LC_1RE0RD_0RF0LF_1RG1RC_0LB1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
