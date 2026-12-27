(* CTL7D_5440.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5440) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5440_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0LF_1LA1RE_1LF1RD_0LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0RF_1RA1LE_1RF1LD_0RG0RB_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_01 : ~halts (TM_from_str "1RB1LC_0RC0RF_0RD0LG_1LE---_1LD1LF_0RB1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_0LD0RG_1RE---_1RD1RF_0LB1RG_1LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_02 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD0RE_0LE0RA_1LB1RF_1LA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RC_1RD0LE_0RE0LA_1RB1LF_1RA0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5440_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD---_1LB1LF_0RF0LF_0LB0RG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD---_1RB1RF_0LF0RF_0RB0LG_1LF1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_04 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1LG0RB_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1RG0LB_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_05 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RE0RB_1RF0RG_0LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LE0LB_1LF0LG_0RG0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_06 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RF0RB_0LC0RG_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LF0LB_0RC0LG_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5440_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RG_0RE0LD_1RF1RB_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LG_0LE0RD_1LF1LB_1RA1LE_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_08 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0LD_1LE0LF_1RA1RG_0RA0LA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0RD_1RE0RF_1LA1LG_0LA0RA_0LB1LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5440_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RC1RD_1LE0RB_0LA0LD_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LC1LD_1RE0LB_0RA0RD_1LG0RE_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5440_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA1LB_1RE1RC_---1RF_1RF0LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA1RB_1LE1LC_---1LF_1LF0RB_0LD1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1LF_1LG1RE_---0RF_1LC1RB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1RF_1RG1LE_---0LF_1RC1LB_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_12 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LD1RE_0LA1LB_1LB1RF_1LD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RD1LE_0RA1RB_1RB1LF_1RD0LG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_13 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA0RF_1LF1LE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA0LF_1RF1RE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_14 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD1LA_1RA1RF_0LC1LE_---0RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD1RA_1LA1LF_0RC1RE_---0LG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5440_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RG0RD_0LE1RF_1LA0LE_1RC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0LG0LD_0RE1LF_1RA0RE_1LC0LD_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_16 : ~halts (TM_from_str "1RB1LE_0LC1LA_1LC0LD_0LE1LD_1RF---_0RG0RF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_1RC0RD_0RE1RD_1LF---_0LG0LF_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5440_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1LA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1RA_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5440_18 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1LE_0RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RG_1LA1RE_1LF0LF_1RC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LG_1RA1LE_1RF0RF_1LC1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_20 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LD1LE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RD1RE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LE1RE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RE1LE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5440_22 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0LG_1LA---_0LF1LF_0RA0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0RG_1RA---_0RF1RF_0LA0RF_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_23 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0LA_1LC0LF_1LB0RB_0LG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0RA_1RC0RF_1RB0LB_0RG---_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5440_24 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RB_0RG1LA_1LF1RD_0RC0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD1LB_0LG1RA_1RF1LD_0LC0LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
