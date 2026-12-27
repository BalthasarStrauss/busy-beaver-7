(* CTL7D_4796.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4796) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_1LB0LC_0RA---_1RA0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_1RB0RC_0LA---_1LA0LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_0LE0LC_1RC---_1LG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_0RE0RC_1LC---_1RG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_02 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG1LD_0LE0LC_1RE0RA_1LG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG1RD_0RE0RC_1LE0LA_1RG1RF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RF0LD_1RE0LC_1LD---_0RA0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1LF0RD_1LE0RC_1RD---_0LA0LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0LG_0RA1RB_0RE---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0RG_0LA1LB_0LE---_0RC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LB0RD_1LA1LD_1RA0RC_1RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RB0LD_1RA1RD_1LA0LC_1LG0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LC0RD_1LA1LD_1RA0RC_1RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RC0LD_1RA1RD_1LA0LC_1LG0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_0LC1LC_1RA0LC_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RE0RD_0RC1RC_1LA0RC_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_08 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RE1LD_0RE0LE_1LC1LF_1RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LE1RD_0LE0RE_1RC1RF_1LA0LD_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LE_0LG1LE_1LG0RA_1LG1RE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RE_0RG1RE_1RG0LA_1RG1LE_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_10 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1RB_1LA1LE_0LA0LD_0LF0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1LB_1RA1RE_0RA0RD_0RF0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4796_11 : ~halts (TM_from_str "1RB1RF_1RC0RE_1RD0RA_1LE1RC_1RC1LE_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1LD0LA_1RE1LC_1LC1RE_---1RG_1RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_12 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RE_1LE0LD_0LF0RG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LE_1RE0RD_0RF0LG_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_13 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LA_1LE0LD_1RA0LB_0RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RA_1RE0RD_1LA0RB_0LG0LB_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_14 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LF_1LE0LD_1RA0LB_1RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RF_1RE0RD_1LA0RB_1LG0LB_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_15 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LE_1RB0RB_0LC0RA_1RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0RE_1LB0LB_0RC0LA_1LG---_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_16 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0LB_1RA0LE_0LA0LC_1RG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0RB_1LA0RE_0RA0RC_1LG---_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_17 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF0RD_1LE0RG_0LB0LE_0RA---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1RF0LD_1RE0LG_0RB0RE_0LA---_1RC1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_18 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_19 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RD0RC_1LE0LB_1LF0LE_1RB0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LD0LC_1RE0RB_1RF0RE_1LB0RC_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4796_20 : ~halts (TM_from_str "1RB1RG_0RC0RC_1RD0LF_1LE0RA_---1LF_1LC0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LC_1LD0RF_1RE0LA_---1RF_1RC0RD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_21 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD0RB_0LD0RE_1LF0RC_1LA---_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD0LB_0RD0LE_1RF0LC_1RA---_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_22 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD0RA_1LE1RD_1RC1LF_0LB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RD0LA_1RE1LD_1LC1RF_0RB0RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4796_23 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD1LF_0RE0LE_1RA0RE_0LB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD1RF_0LE0RE_1LA0LE_0RB1LD_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4796_24 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1RG_1RA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
