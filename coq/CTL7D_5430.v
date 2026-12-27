(* CTL7D_5430.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5430) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_00 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0RE0LD_1RF1RB_1LA1RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0LE0RD_1LF1LB_1RA1LE_1RD1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_01 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RE_1LE1LD_0RA1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LE_1RE1RD_0LA1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RD_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_03 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0RF_0LE1RG_1LA1RF_1LF0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD0LF_0RE1LG_1RA1LF_1RF0RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_04 : ~halts (TM_from_str "1RB1RA_0RC1RD_0LD1RA_1LE0LG_---1LF_1RC0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_0RD1LA_1RE0RG_---1RF_1LC0RD_0RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_05 : ~halts (TM_from_str "1RB1RA_1LB0RC_1LF1RD_0RE0RC_0LC1RG_0RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_1RF1LD_0LE0LC_0RC1LG_0LA0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_06 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD0LG_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_07 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD0LG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_08 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD0RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD0LG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_09 : ~halts (TM_from_str "1RB1RA_1LC---_1LD0LD_1LE0LA_0RF0LB_0RG1RF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD0RD_1RE0RA_0LF0RB_0LG1LF_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_10 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LF0LD_1LE1LC_1LB0LF_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RF0RD_1RE1RC_1RB0RF_1LG0LD_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_11 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE1LD_0LC1LC_1RF1RG_1LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE1RD_0RC1RC_1LF1LG_1RG0LA_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_12 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RB1LD_1RA0LE_0LF0LA_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0LB1RD_1LA0RE_0RF0RA_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0RE_0LF0LE_1RA0RC_1LB1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD0LE_0RF0RE_1LA0LC_1RB1RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD0RE_0LF0LE_1RA0LF_1LB1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RD0LE_0RF0RE_1LA0RF_1RB1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5430_15 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD0RG_0LF0LE_1RA0LF_1LB1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RD0LG_0RF0RE_1LA0RF_1RB1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5430_16 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1LE1RD_1LB0LD_---0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1RE1LD_1RB0RD_---0RB_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5430_17 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1LE1RD_1LB0LD_---0RA_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1RE1LD_1RB0RD_---0LA_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_18 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LA0LF_0RG1LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RA0RF_0LG1RB_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_19 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1LC_1LA0LE_0RF0LG_1RG1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1RC_1RA0RE_0LF0RG_1LG1LA_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_20 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LE1RD_0LF0RB_---0LD_0LG1LB_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RE1LD_0RF0LB_---0RD_0RG1RB_1LG1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_21 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0LD_1LB1LD_1RA1RE_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE0RD_1RB1RD_1LA1LE_---0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_22 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA1LD_1LE1LC_1RF0LE_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA1RD_1RE1RC_1LF0RE_1RD1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_23 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_1RE0LC_---0RF_1RG1RA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD1LC_1LE0RC_---0LF_1LG1LA_1LE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5430_24 : ~halts (TM_from_str "1RB1RB_1LC1LE_---1RD_0LE1LD_1LA0LF_0RG1LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_---1LD_0RE1RD_1RA0RF_0LG1RB_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
