(* CTL7D_5097.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5097) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LG1LD_1LE0LA_0RF0RB_---1RA_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RG1RD_1RE0RA_0LF0LB_---1LA_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_0LE1LD_1RF0LG_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_0RE1RD_1LF0RG_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE1LD_1LC0LC_0RG0RF_---1LA_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE1RD_1RC0RC_0LG0LF_---1RA_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RG_1RE0LD_1LF0RC_0LG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LG_1LE0RD_1RF0LC_0RG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_04 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD1RE_1LB1RC_1RF0LB_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_0LD1LE_1RB1LC_1LF0RB_1RE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1LC_1RE0RA_0LF0RG_---1LG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1RC_1LE0LA_0RF0LG_---1RG_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RB_1LE0LF_---0LD_1LG0RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD1LB_1RE0RF_---0RD_1RG0LB_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5097_07 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_0LF0LB_1LD0RG_1LG0LA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_0RD---_0RF0RB_1RD0LG_1RG0RA_1LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_08 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RE_0LA1LD_1LF1RB_1LG1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD0LE_0RA1RD_1RF1LB_1RG1RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_09 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RB_---1LA_0LF1LC_1LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0LB_---1RA_0RF1RC_1RB1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_10 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RB_---1LA_0LF1LC_1LB1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0LB_---1RA_0RF1RC_1RB1LG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_11 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RB_---1LA_0RC1LC_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LB_---1RA_0LC1RC_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_12 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RB_---1LA_0RC1RB_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LB_---1RA_0LC1LB_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_13 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD1LC_0LA1LE_1LG0RB_1RD1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD1RC_0RA1RE_1RG0LB_1LD1LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_14 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1RB_1LE0LF_0RA0LD_0LE0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1LB_1RE0RF_0LA0RD_0RE0LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_15 : ~halts (TM_from_str "1RB1RF_0LC0LF_0LD1LC_0RE0LB_0RA---_1RG0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0RD1RC_0LE0RB_0LA---_1LG0RG_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_16 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD0RC_0LE0LD_1RF0LG_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD0LC_0RE0RD_1LF0RG_1LA---_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_17 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1LD_1LE1RD_1RB1LG_1LD1LF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_---1RD_1RE1LD_1LB1RG_1RD1RF_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5097_18 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE0LD_1LB1LG_0RF---_1RA0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE0RD_1RB1RG_0LF---_1LA0LC_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_19 : ~halts (TM_from_str "1RB1RF_0LC1LB_---1LD_1LE0RA_1RD0LB_1RG1RA_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_---1RD_1RE0LA_1LD0RB_1LG1LA_1RE1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_20 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_1LE1LA_0LB---_1RA0RG_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_1RE1RA_0RB---_1LA0LG_0LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_21 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_1LE1LA_0LB---_1RA0RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_1RE1RA_0RB---_1LA0LG_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_22 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RD0RC_1LE1RB_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LB_1LD0LC_1RE1LB_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5097_23 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RD0RC_1LE1RB_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LD_1LD0LC_1RE1LB_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5097_24 : ~halts (TM_from_str "1RB1RF_0RC---_0LC0RD_1LE0LA_0LF1LA_0RG0LD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0RC0LD_1RE0RA_0RF1RA_0LG0RD_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
