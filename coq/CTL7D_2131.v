(* CTL7D_2131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_0RE1RD_1RC0RC_1LA0LG_---0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_0LE1LD_1LC0LC_1RA0RG_---0RA_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RG_0LA0LF_1RA1LF_1RD1LD_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LG_0RA0RF_1LA1RF_1LD1RD_0RG0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RB_1LA---_0LA0RF_1RG0LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LB_1RA---_0RA0LF_1LG0RE_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA---_1RF0LA_1LG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_0RA---_1LF0RA_1RG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_04 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RD_1LA0LE_0LA1RF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0LD_1RA0RE_0RA1LF_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_0LD---_1LA1RD_0LF1LG_0LC0LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_0RD---_1RA1LD_0RF1RG_0RC0RF_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE0LA_1LA1LC_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE0RA_1RA1RC_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1LB_1LA1LC_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1RB_1RA1RC_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LF_1LA---_0LA1RC_0RA0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RF_1RA---_0RA1LC_0LA0RG_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2131_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RA_0LA1LC_0LF0LD_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LA_0RA1RC_0RF0RD_1LB0LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2131_10 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LE1RA_0LA0LB_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RE1LA_0RA0RB_1LG0LA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_11 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RB_1LA---_0LA0LG_0LC0LA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LB_1RA---_0RA0RG_0RC0RA_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA1RB_1RD0LF_1LD0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA1LB_1LD0RF_1RD0RC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_1RA0RF_0LG1LD_---1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_1LA0LF_0RG1RD_---1LG_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2131_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD1RF_0LA0LE_1LD1LA_1RG0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD1LF_0RA0RE_1RD1RA_1LG0RG_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_15 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA0RE_0LA0RF_1RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA0LE_0RA0LF_1LG0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_16 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LB---_0LA0RF_0LG1RG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RB---_0RA0LF_0RG1LG_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_17 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RB_1LE---_1LF0RF_0LA0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LB_1RE---_1RF0LF_0RA0RG_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_18 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_1RA1RG_0LD1LA_---0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_1LA1LG_0RD1RA_---0RG_1LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_19 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LE_1LE1LD_1RG1LF_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RE_1RE1RD_1LG1RF_0RC0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_20 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0LC_0LA1LF_0LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0RC_0RA1RF_0RG1LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_21 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LD_0LD0LG_0LF1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RD_0RD0RG_0RF1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2131_22 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_1LE1LG_1RF1LD_---0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LA_1RE1RG_1LF1RD_---0RG_0LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_23 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1LE_1LE---_1LF0RC_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1RE_1RE---_1RF0LC_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2131_24 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RG1RD_0LA0RF_1LA0LF_1RD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LG1LD_0RA0LF_1RA0RF_1LD1RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
