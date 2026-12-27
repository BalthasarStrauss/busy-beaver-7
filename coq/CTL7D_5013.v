(* CTL7D_5013.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5013) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_00 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RF0LD_1LE1RB_0LC1LE_0RA---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LF0RD_1RE1LB_0RC1RE_0LA---_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5013_01 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RG_0LA1LE_0RA1LF_1LC---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LG_0RA1RE_0LA1RF_1RC---_0LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_02 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RE_0LG1LC_0RD0RF_---0RB_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LE_0RG1RC_0LD0LF_---0LB_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LC0RE_1RD0RF_1RG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_1RC0LE_1LD0LF_1LG---_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LA0LD_1LE0RA_1LC0LG_1LB0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RA0RD_1RE0LA_1RC0RG_1RB0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RB_0RF0LE_0LA1RE_---1RA_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LB_0LF0RE_0RA1LE_---1LA_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_06 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0LB_1LA1RE_0RF0RC_---0RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RD0RB_1RA1LE_0LF0LC_---0LG_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LC1RC_1RB0RF_1RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1RC1LC_1LB0LF_1LG---_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LC_0LE0LD_0LF1RA_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RC_0RE0RD_0RF1LA_0RG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_1LA0LE_1LC1LA_0RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_1RA0RE_1RC1RA_0LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_1LA0LE_1LC1LA_0RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_1RA0RE_1RC1RA_0LG1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LC_1LE1LD_1RF1RC_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RC_1RE1RD_1LF1LC_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_13 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_1LE0LG_0LF1RF_1RA1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_1RE0RG_0RF1LF_1LA1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LD1LC_1RE0LA_1RF1LA_0LG0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_1RD1RC_1LE0RA_1LF1RA_0RG0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_15 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LA1LC_1RF0LE_0LD1LD_0RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RA1RC_1LF0RE_0RD1RD_0LD0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5013_16 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RB0RD_1RE0RG_1LF1RB_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_1LB0LD_1LE0LG_1RF1LB_1RA0RF_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_17 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1RC_1LG1LA_0RF0LF_---1RC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RD1LC_1RG1RA_0LF0RF_---1LC_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_18 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_0LE1LD_1RF1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_0RE1RD_1LF1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_19 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_0RB1LE_0LF1LE_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_0LB1RE_0RF1RE_0RC0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_20 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1LE1LD_0LF0LE_1RF0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1RE1RD_0RF0RE_1LF0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_21 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1RE1LD_0RB1LF_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1LE1RD_0LB1RF_0RC0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_22 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1RF_1LE0RF_0LA0LE_1LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD1LF_1RE0LF_0RA0RE_1RG---_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_23 : ~halts (TM_from_str "1RB0LD_0RC0RD_0LD0RG_1LD1LE_1RF0LC_1RA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_0RD0LG_1RD1RE_1LF0RC_1LA0LF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5013_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RE_1LA0LA_0LF0RG_0RA---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LE_1RA0RA_0RF0LG_0LA---_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
