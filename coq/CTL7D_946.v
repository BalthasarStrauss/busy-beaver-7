(* CTL7D_946.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 946) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_946_00 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1RG_0LE0RC_0LF1LD_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1LG_0RE0LC_0RF1RD_1LG1RC_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_946_01 : ~halts (TM_from_str "1RB1LC_0RC1RD_0LD1RG_0LE0RC_0LF1LD_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0RD1LG_0RE0LC_0RF1RD_1LG1RG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_02 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LF_0RE0RF_1RF0RC_0RG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RF_0LE0LF_1LF0LC_0LG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_03 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LG_0RE0LC_1RF---_1RC1RB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RG_0LE0RC_1LF---_1LC1LB_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_04 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RG_0LE1RF_1RD1LE_1LD0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LG_0RE1LF_1LD1RE_1RD0LA_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_946_05 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA1RF_1RE0RG_1LA0RE_---0LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA1LF_1LE0LG_1RA0LE_---0RA_0RG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_946_06 : ~halts (TM_from_str "1RB1LC_0RC1RE_0RD0LG_0LE0LA_1LD1LF_1RC---_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_0LD0RG_0RE0RA_1RD1RF_1LC---_1LF1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_07 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0LD_1LA0LF_0RG0LF_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0RD_1RA0RF_0LG0RF_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_08 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_1LA0LG_1LG1RF_1RD0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_1RA0RG_1RG1LF_1LD0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_09 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RG_1LA1LE_0LC0RF_1RD1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LG_1RA1RE_0RC0LF_1LD1LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1LE_0LA0RF_1RF0LB_---0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1RE_0RA0LF_1LF0RB_---0LG_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_11 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1RB_1LA1RG_0RF0LF_---0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1LB_1RA1LG_0LF0RF_---0RD_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_12 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD1RF_1RB0LG_1LA0RF_1RB0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD1LF_1LB0RG_1RA0LF_1LB0RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_13 : ~halts (TM_from_str "1RB1LC_0RC1RF_0RD1LE_1RE1LD_1LF1RG_---0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_0LD1RE_1LE1RD_1RF1LG_---0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_14 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_0LE---_1LA1LE_1RD0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_0RE---_1RA1RE_1LD0LG_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_15 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LE_1LE---_1LG1LA_0RB1RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RE_1RE---_1RG1RA_0LB1LA_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_16 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD0LD_1LC0LE_1RB1LE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD0RD_1RC0RE_1LB1RE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_17 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD0RG_0LE1LD_0LG1LA_1RD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD0LG_0RE1RD_0RG1RA_1LD---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_18 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LC_0RE0LF_0LF1RA_1LB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RC_0LE0RF_0RF1LA_1RB1RF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_19 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LC_0RE0LG_0LF1RA_1LB1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RC_0LE0RG_0RF1LA_1RB1RF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_20 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0RA_0RE1LF_1RF---_1LA0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0LA_0LE1RF_1LF---_1RA0RD_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_21 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD1LF_1RE0LD_0LF0RC_0LB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD1RF_1LE0RD_0RF0LC_0RB1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_22 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD1RF_1RE0LD_1LE0LA_0RE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD1LF_1LE0RD_1RE0RA_0LE0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_23 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LE_1LE0LD_1RF1LA_0LG0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RE_1RE0RD_1LF1RA_0RG0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_946_24 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1LG_1RE1LD_1RF0LA_1RG1RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD1RG_1LE1RD_1LF0RA_1LG1LE_0LA0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
