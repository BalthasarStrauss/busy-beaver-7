(* CTL7D_430.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 430) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_00 : ~halts (TM_from_str "1RB0LA_1RC1RB_1RD0RA_1LE0RG_1LA0LF_1RD1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1LD0LA_1RE0LG_1RA0RF_1LD1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_01 : ~halts (TM_from_str "1RB0LA_1RC1RC_1LD1RE_1LF0RC_1RD0RA_1RA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_1RD1LE_1RF0LC_1LD0LA_1LA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_430_02 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1LG_0RE---_1RF1RA_1LG1LC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1RG_0LE---_1LF1LA_1RG1RC_0RC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_03 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RE_1LE0RG_1RA0RF_1LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LE_1RE0LG_1LA0LF_1RA1RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RG_0LA0LE_1RD0RF_0LC1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LG_0RA0RE_1LD0LF_0RC1LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_05 : ~halts (TM_from_str "1RB0LB_0LC0LF_---1LD_1LE1LA_0RD1LA_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_---1RD_1RE1RA_0LD1RA_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE1LD_0LB0LA_1RF---_0LG0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE1RD_0RB0RA_1LF---_0RG0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LE0LD_1LC1LA_1RF0RC_---0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RE0RD_1RC1RA_1LF0LC_---0LG_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_08 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD1LC_0RE1RD_1LB1RE_0LG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LD1RC_0LE1LD_1RB1LE_0RG1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_09 : ~halts (TM_from_str "1RB0LB_0LC1RB_0RE1LD_1LC0LA_1LF1RE_---0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LB_0LE1RD_1RC0RA_1RF1LE_---0RG_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_10 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_0LE0LA_1RA0LG_1LB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_0RE0RA_1LA0RG_1RB0LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_11 : ~halts (TM_from_str "1RB0LB_0LC1RF_1RD1LC_0RG1RE_0RF0LE_1LA1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_1LD1RC_0LG1LE_0LF0RE_1RA1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_12 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE0LE_0LA1LD_0LG1RF_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE0RE_0RA1RD_0RG1LF_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_13 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1LF_1RE---_0RF0RD_1LG1RB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1RF_1LE---_0LF0LD_1RG1LB_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_14 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1LB0LF_1LF0RE_0RG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_1RD1LE_1RB0RF_1RF0LE_0LG1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_15 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD---_1RE0LG_0RF0RA_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD---_1LE0RG_0LF0LA_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_16 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0LG_1RE1RB_1LF---_0RD0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0RG_1LE1LB_1RF---_0LD0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_17 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0RA_1LE0LG_0LG1LF_0LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0LA_1RE0RG_0RG1RF_0RA---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_18 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0LF_1RE0LA_1LB0RD_1LG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0RF_1LE0RA_1RB0LD_1RG0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_19 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE1LG_1LF1RE_0LA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE1RG_1RF1LE_0RA1RF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_20 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG1RF_1LG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG1LF_1RG---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_21 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA0LC_1LE1RE_1RF1RC_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA0RC_1RE1LE_1LF1LC_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_22 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LE0RA_0LF0RE_1LG---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1LF_0RE0LA_0RF0LE_1RG---_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_23 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RE_0RE---_1LB0LA_1LB1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1LE_0LE---_1RB0RA_1RB1RG_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_430_24 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RB_1LE---_1LF0LF_1RF1LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LB_1RE---_1RF0RF_1LF1RC_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
