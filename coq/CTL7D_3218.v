(* CTL7D_3218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RE_1LA0LA_0RF0RA_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LE_1RA0RA_0LF0LA_1LA1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_1RE0LA_1RB0LB_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LF_1LE0RA_1LB0RB_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3218_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LG_1LA1LD_0RB1RF_1RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0RG_1RA1RD_0LB1LF_1LG0LA_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_0RA0LE_1LC0LE_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_0LA0RE_1RC0RE_1LG0LD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_0LE0RD_1LA0RF_1LD1RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD---_0RE0LD_1RA0LF_1RD1LA_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_05 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LA_1RE1RE_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD1RA_1LE1LE_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_06 : ~halts (TM_from_str "1RB0LE_0LC---_0RD0RC_1LE1LG_1RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_0LD0LC_1RE1RG_1LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RC1LA_1LF0LD_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RE1RA_0LC1RA_1RF0RD_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1RE1RE_1LG0LB_1RD1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1LE1LE_1RG0RB_1LD1RA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_09 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RD1LC_1LB0RC_1LF1RE_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LD1RC_1RB0LC_1RF1LE_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_10 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LA0RC_0RA1LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RA0LC_0LA1RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_11 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_0RA1LF_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_0LA1RF_1RG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_12 : ~halts (TM_from_str "1RB0LE_0LC1RB_---1RD_1LE0RG_1RF1LA_1RC1LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_---1LD_1RE0LG_1LF1RA_1LC1RF_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_13 : ~halts (TM_from_str "1RB0LE_0LC1RE_---0LD_1LA1LD_1RF0LG_0RG1RA_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_---0RD_1RA1RD_1LF0RG_0LG1LA_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LD1LC_1LE0RE_1RB1LA_1RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RD1RC_1RE0LE_1LB1RA_1LG1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_15 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RD_1LE0RG_0LF1LD_0LA1LB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LD_1RE0LG_0RF1RD_0RA1RB_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_16 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_1LA0RE_1RF0LA_1RG0LA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_1RA0LE_1LF0RA_1LG0RA_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_17 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1RF_1LB1LE_0LB1LD_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD1LF_1RB1RE_0RB1RD_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3218_18 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LA_1LA0LG_1LF1LD_1RF0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RA_1RA0RG_1RF1RD_1LF0LE_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3218_19 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LB1RC_1LA1RB_0LB1LF_1LG1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RB1LC_1RA1LB_0RB1RF_1RG1LC_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_20 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0LA_1LA0LD_1RG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LF_1RE0RA_1RA0RD_1LG---_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_21 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LE0LE_1RF0LD_0RG0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD---_1RE0RE_1LF0RD_0LG0LA_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_22 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LA_1LC1LC_1LA0LF_1LG---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1RA_1RC1RC_1RA0RF_1RG---_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_23 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0RA_1RE---_1LF1LG_0LA1LE_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0RD0LA_1LE---_1RF1RG_0RA1RE_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3218_24 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1LE1LA_1LF0LC_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD1RA_1RE1RA_1RF0RC_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
