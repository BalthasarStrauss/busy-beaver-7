(* CTL7D_5056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5056) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_00 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1LA_---1LC_1RG1RF_0RF1RG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1RA_---1RC_1LG1LF_0LF1LG_0LC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5056_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_---0LD_1LE0LD_1RF1LG_0RA1RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_---0RD_1RE0RD_1LF1RG_0LA1LE_0RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD1RC_1LE0RG_1LF0LE_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD1LC_1RE0LG_1RF0RE_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD1LC_0RE0LF_0RA1RE_0LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD1RC_0LE0RF_0LA1LE_0RC1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RG_0LD0LF_0LC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LA0LG_0RD0RF_0RC0LD_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5056_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LB_1RE0LF_0RG0RD_1LE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RB_1LE0RF_0LG0LD_1RE---_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LC_1LA0LG_1RF0RE_0LF1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RC_1RA0RG_1LF0LE_0RF1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_1RC0LA_1RC1LA_1RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_1LC0RA_1LC1RA_1LG0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LF1LD_1LE0RD_1LA0LB_0RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RF1RD_1RE0LD_1RA0RB_0LG1RF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_09 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RF1LD_1LE0LC_1LA1RG_0RF0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LF1RD_1RE0RC_1RA1LG_0LF0LB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_1LA1RF_1LG0RB_1LE1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1LB_1RA1LF_1RG0LB_1RE1RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LF1RB_1LA0RF_1LG1RC_1RD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RF1LB_1RA0LF_1RG1LC_1LD0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_12 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD1RC_---1LA_1LF1LA_0RB1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD1LC_---1RA_1RF1RA_0LB1RG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE1RD_1RG0RC_1LF1LF_0LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE1LD_1LG0LC_1RF1RF_0RA0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5056_14 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LA0LF_1LG1LF_0LA1RG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RA0RF_1RG1RF_0RA1LG_0LF0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_15 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_16 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LE_1LC0RF_0LA1LD_1LE0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RE_1RC0LF_0RA1RD_1RE0LG_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_17 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RG_0LE1LE_1RF0LD_0RE1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LG_0RE1RE_1LF0RD_0LE1LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_18 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_0RG0LE_1LF1RF_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_0LG0RE_1RF1LF_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_19 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RE_1LA0RF_1RG0LF_0RD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LE_1RA0LF_1LG0RF_0LD1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5056_20 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RA_1LA1RB_1LF1LE_0LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD0LA_1RA1LB_1RF1RE_0RB1RG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_21 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD1RA_1LE1LD_0RB1LG_1RE1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0RD1LA_1RE1RD_0LB1RG_1LE1LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_22 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD1RG_1LE1LD_0RB0LB_1RE1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_0RD1LG_1RE1RD_0LB0RB_1LE1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_23 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RC_1LE0RG_1LF0LE_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LC_1RE0LG_1RF0RE_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5056_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_0RF0LA_1LA1RG_1RG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_0LF0RA_1RA1LG_1LG0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
