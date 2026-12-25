(* CTL7D_497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0RD_1LA1LB_1RE0RF_0LB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD0LD_1RA1RB_1LE0LF_0RB0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LD_1LA0LC_1RA0LF_1LE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD1RD_1RA0RC_1LA0RF_1RE1RF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RB1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LB1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_497_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_0RA1LB_---1RF_1RG1RD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0LD_0LA1RB_---1LF_1LG1LD_1RC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_497_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0LC1LF_1RB1RF_0LB0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA1RD_0RC1RF_1LB1LF_0RB0LB_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LA1RC_1RB0RF_1RA---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_1RA1LC_1LB0LF_1LA---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0RD_0RF1RC_0LA1LC_1LG0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0LD_0LF1LC_0RA1RC_1RG0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_497_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE1RD_---0RC_0LF1LA_0RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE1LD_---0LC_0RF1RA_0LA1RF_1LC0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0RD_1LA1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0LD_1RA1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA1LD_0RB1LA_0RD---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RA1RD_0LB1RA_0LD---_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LE1LD_0LF1RC_0RA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA0RD_1RE1RD_0RF1LC_0LA1RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_497_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA1LD_1LA1LD_1RB0RF_0LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LA1RD_1RA1RD_1LB0LF_0RC1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_497_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD0LD_1RE1LD_1LF0RF_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LD0RD_1LE1RD_1RF0LF_1RA0RC_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE1LD_1LA---_0RA0RF_0LA0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE1RD_1RA---_0LA0LF_0RA0LC_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_15 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE0LA_0RB0RA_1RB1RF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_1RE0RA_0LB0LA_1LB1LF_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1RE1LB_1LF0LE_1RD1LA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_1LE1RB_1RF0RE_1LD1RA_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LB_0LF1LA_1RD1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RB_0RF1RA_1LD1LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1RE1LA_1RA0LE_1LG1RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1LE1RA_1LA0RE_1RG1LF_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_19 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA0LD_0LE0LC_1LA0RF_0RA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RA0RD_0RE0RC_1RA0LF_0LA1LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA0RD_1LF1LE_0LD---_1RB1RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RA0LD_1RF1RE_0RD---_1LB1LG_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1RE---_1LF1RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RC_1LE---_1RF1LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_22 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_---1LB_0RA0LB_1RG1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0LD_---1RB_0LA0RB_1LG1LA_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LB1LC_1RA0LA_0LD1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_1RB1RC_1LA0RA_0RD1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_497_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_1LC0LC_1LF0LA_0RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_1RC0RC_1RF0RA_0LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
