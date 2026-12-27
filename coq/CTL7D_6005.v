(* CTL7D_6005.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6005) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_00 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0RC1LE_0LF1LD_1LD1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0LC1RE_0RF1RD_1RD1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_01 : ~halts (TM_from_str "1RB1RD_0LC1LA_0LD1LA_1LB1LE_1LG1RF_1RE0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RA_0RD1RA_1RB1RE_1RG1LF_1LE0LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_02 : ~halts (TM_from_str "1RB1RD_0RC1LG_0RD---_1LE1RF_1RD0LG_1LF0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RG_0LD---_1RE1LF_1LD0RG_1RF0LA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6005_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_0RD---_1LC0RE_1LF0LB_0LF1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_0LD---_1RC0LE_1RF0RB_0RF1RA_0LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_04 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_0LG1LF_0LA1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_0RG1RF_0RA1RB_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_05 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RD1LA_1RA1LE_0LF0LE_0LG---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LD1RA_1LA1RE_0RF0RE_0RG---_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LF1LD_1RE0LC_---1RC_1RG0RA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RF1RD_1LE0RC_---1LC_1LG0LA_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LB_1RA0LF_0RD0RG_0RA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA0RB_1LA0RF_0LD0LG_0LA1RF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6005_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA---_1RA0LE_0LD1LF_0RG1LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA---_1LA0RE_0RD1RF_0LG1RG_0RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_09 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD0LG_1LE0RD_1RF0LB_0LA1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_1RD0RG_1RE0LD_1LF0RB_0RA1LD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_10 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD---_0RB1LE_0LD0LF_0RF1LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD---_0LB1RE_0RD0RF_0LF1RG_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_11 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LB1LD_0RA---_1LC0RE_0LG0RC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1RB1RD_0LA---_1RC0LE_0RG0LC_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6005_12 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RG1LD_1RA0LE_1RA0LF_0LD0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LG1RD_1LA0RE_1LA0RF_0RD0RC_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_13 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD---_0LD1RA_1LF0RA_0RB0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD---_0RD1LA_1RF0LA_0LB0LG_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_14 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LF0LD_0RA1LF_1RA---_1RG0LC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RF0RD_0LA1RF_1LA---_1LG0RC_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LG1LD_1LE1RA_1LF0RA_1LB0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RG1RD_1RE1LA_1RF0LA_1RB0LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB1LE_0LD0RF_1RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_0RB1RE_0RD0LF_1LG1LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_1RE1LG_1LF1RE_---1LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_1LE1RG_1RF1LE_---1RC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE0RA_0RF0LC_---1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE0LA_0LF0RC_---1LA_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_19 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LE1LD_0RE0LG_1RA0LB_0RA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RE1RD_0LE0RG_1LA0RB_0LA1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LG1LD_0RE1RB_0LB0RA_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RG1RD_0LE1LB_0RB0LA_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_21 : ~halts (TM_from_str "1RB1RE_1RC---_0LC1LD_0RE1LE_0RF0RG_0RG1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RC1RD_0LE1RE_0LF0LG_0LG1LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_22 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RD1LD_0LE0RA_1LA1LG_1LE0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_1LD1RD_0RE0LA_1RA1RG_1RE0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_23 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RE0RD_0RB---_1RF1RA_1LG0LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1LE0LD_0LB---_1LF1LA_1RG0RF_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6005_24 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0RA_1LB0LE_0LC0LG_1RA---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD0LA_1RB0RE_0RC0RG_1LA---_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
