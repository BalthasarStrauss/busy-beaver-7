(* CTL7D_3170.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3170) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_0LE---_1LA1RE_0LA0LG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_0RE---_1RA1LE_0RA0RG_0LF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE1LB_0RA1RF_0LC1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE1RB_0LA1LF_0RC1LG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3170_02 : ~halts (TM_from_str "1RB1LF_1LC0RF_---0LD_1LE0RA_0RB0LB_1LG0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_---0RD_1RE0LA_0LB0RB_1RG0RG_1LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_03 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RA0LD_1LE1LA_1LB0LG_0LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LA0RD_1RE1RA_1RB0RG_0RC0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_04 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1RC_1LE0RE_---1LA_0RG0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD1LC_1RE0LE_---1RA_0LG0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_05 : ~halts (TM_from_str "1RB1LF_1LC1LD_0LD1LB_1RE0LF_0RD0RG_0LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_0RD1RB_1LE0RF_0LD0LG_0RD0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3170_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD1LC_---1RE_1RG0LB_0RC0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD1RC_---1LE_1LG0RB_0LC0RA_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RG1RE_1RB0RB_---0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1RA_0LG1LE_1LB0LB_---0RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LD1LC_1RE0RA_---0RB_1RA1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RD1RC_1LE0LA_---0LB_1LA1RG_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LF0LD_1LA0LB_0RA0RG_0LD0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RF0RD_1RA0RB_0LA0LG_0RD0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RG_0LE1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LG_0RE1LE_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0RD_0RG1LE_0RA1RA_1LD0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0LD_0LG1RE_0LA1LA_1RD0LC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_12 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD---_0LF1RE_1RD0RG_0LB1LA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD---_0RF1LE_1LD0LG_0RB1RA_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3170_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_1RB0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_1LB0LA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_14 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RB_1LE0LD_1RF1LA_0LG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LB_1RE0RD_1LF1RA_0RG0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_15 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_0LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_0RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_16 : ~halts (TM_from_str "1RB1LF_1RC0RE_0RD1RE_1LA0LG_1RD1RC_1RE1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0LD1LE_1RA0RG_1LD1LC_1LE1RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_17 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0LF1LC_1RG0LA_1RF0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RA_0RF1RC_1LG0RA_1LF0RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RE_0RA1LC_0RB0LE_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LE_0LA1RC_0LB0RE_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_19 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_1RE0RA_1LC1RF_0LF0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RA_1LE0LA_1RC1LF_0RF0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_20 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_1LB0LG_1LB0LA_0RB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_1RB0RG_1RB0RA_0LB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_21 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0RG_1RE0RF_1LA1LA_1LA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD0LG_1LE0LF_1RA1RA_1RA0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_22 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_1RE0LG_1LA0RA_1RE0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_1LE0RG_1RA0LA_1LE0RG_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_23 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LD_1RE0LA_0RF0RD_1RG0LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RD_1LE0RA_0LF0LD_1LG0RA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3170_24 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RF1LD_0LE0LC_1LC0LA_1LC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1LF1RD_0RE0RC_1RC0RA_1RC1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
