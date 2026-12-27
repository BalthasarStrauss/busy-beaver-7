(* CTL7D_5346.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5346) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RE1LD_1LA0LF_0LG0RA_0LB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LE1RD_1RA0RF_0RG0LA_0RB0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_01 : ~halts (TM_from_str "1RB1RA_1LC1RG_---1LD_1RA0LE_1LF0LA_0LD0LG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_---1RD_1LA0RE_1RF0RA_0RD0RG_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RG1LD_1RA0LE_0LF0LA_1LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LG1RD_1LA0RE_0RF0RA_1RC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_03 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RE_1LE1RC_1RG0LF_1LG0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD0LE_1RE1LC_1LG0RF_1RG0RD_0LA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_04 : ~halts (TM_from_str "1RB1RA_1RC0LC_1RD1RF_1LE---_1LF1LE_0RG0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RC_1LD1LF_1RE---_1RF1RE_0LG0RE_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5346_05 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0LA_0LF0LE_---0LF_1LB1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0RA_0RF0RE_---0RF_1RB1RG_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5346_06 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0LA_1RD0LE_---0LF_1LB1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0RA_1LD0RE_---0RF_1RB1RG_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_07 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD0LE_---0LE_0LF1LE_1RA0RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD0RE_---0RE_0RF1RE_1LA0LG_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_08 : ~halts (TM_from_str "1RB1RA_1RC1RE_0LD0RE_0LF0LE_1RA0LF_1LG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_0RD0LE_0RF0RE_1LA0RF_1RG1RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LC0RD_1LE---_0LF1LE_1LG1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RC0LD_1RE---_0RF1RE_1RG1RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LC0RD_1RE---_0LF1LE_1LG1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RC0LD_1LE---_0RF1RE_1RG1RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LF1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_12 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_13 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LF0LF_0RG1LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RF0RF_0LG1RB_1LF1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_14 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_15 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1LC_1LA1LE_0RE1RF_0LG0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1RC_1RA1RE_0LE1LF_0RG0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_16 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD0LB_1RE1LG_1RA---_0RA0LD_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RD0RB_1LE1RG_1LA---_0LA0RD_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_17 : ~halts (TM_from_str "1RB1RB_1LC1LE_---1LD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_---1RD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_18 : ~halts (TM_from_str "1RB1RB_1LC1LE_---1RD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_---1LD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_19 : ~halts (TM_from_str "1RB1RB_1RC---_0LD0RD_0LE1LC_1RF0LF_0RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_0RD0LD_0RE1RC_1LF0RF_0LG0RD_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_20 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD0RA_1RD1RE_1LF1RA_1LG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_0RD0LA_1LD1LE_1RF1LA_1RG0RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_21 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD0RA_1RD1RE_1LF1RG_0LB0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_0RD0LA_1LD1LE_1RF1LG_0RB0RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5346_22 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD0RB_---1LE_0LF1LE_1LA0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD0LB_---1RE_0RF1RE_1RA0RG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_23 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD1RA_0LE0RG_---1LF_1RD0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD1LA_0RE0LG_---1RF_1LD0RC_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5346_24 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RG_0LF1RE_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LG_0RF1LE_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
