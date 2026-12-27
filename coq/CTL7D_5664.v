(* CTL7D_5664.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5664) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_00 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD1RE_0RC0LD_1RB0RG_---0LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD1LE_0LC0RD_1LB0LG_---0RE_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LA_1LG0RE_1LA0RE_---1LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0RA_1RG0LE_1RA0LE_---1RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1RE_0LA1LD_---0RB_0RA1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1LE_0RA1RD_---0LB_0LA1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0RC0LE_0LA0LD_0RE1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0LC0RE_0RA0RD_0LE1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_---0LE_0RF1RA_1LF0RG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_---0RE_0LF1LA_1RF0LG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1LE---_0RC0LF_1LA1LD_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1RE---_0LC0RF_1RA1RD_0RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_06 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1RC_1LE1LF_1LD0RC_1RA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_0LD1LC_1RE1RF_1RD0LC_1LA1RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1LA_0LC1LF_1LC0RE_1RF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1RA_0RC1RF_1RC0LE_1LF0LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_08 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LC0RB_0LE---_1RF0LF_0RF0LA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RC0LB_0RE---_1LF0RF_0LF0RA_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RB_0LF0LC_0RA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LB_0RF0RC_0LA---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_10 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0LF_1RE0RG_0LF---_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0RF_1LE0LG_0RF---_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_11 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA0LB_0RA0LE_0RF1LE_1RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA0RB_0LA0RE_0LF1RE_1LD0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_1RE1RF_0RC1LB_1LF0LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RD1RB_0LC0LF_0LA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE1RD_1LD1LB_0RC0RF_0RA1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_14 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA1RD_0RF1LE_1LD0LE_---0RB_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA1LD_0LF1RE_1RD0RE_---0LB_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5664_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE0LD_0LC0LB_0RA0RF_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE0RD_0RC0RB_0LA0LF_1LG---_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_16 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RA0LA_0LF1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1LG1RE_0LA0RA_0RF1LA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RA0LA_1RB1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1LG1RE_0LA0RA_1LB1LA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_18 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0RG1LE_0RA1LA_---1RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0LG1RE_0LA1RA_---1LA_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_19 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RC_0LE1LB_1LA0RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LC_0RE1RB_1RA0LC_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_20 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RA_0RA0LE_0RC0LF_1LE0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LA_0LA0RE_0LC0RF_1RE0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_21 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD1LE_1LB1RD_0LF0LB_0RF0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD1RE_1RB1LD_0RF0RB_0LF0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_22 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RA_1RE1LD_0RG1RF_---1RB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LA_1LE1RD_0LG1LF_---1LB_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_0RB0LE_---0LF_1LC1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LG_0LB0RE_---0RF_1RC1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5664_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_1LB1LF_0LE0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_---1RE_1RB1RF_0RE0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
