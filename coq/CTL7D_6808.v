(* CTL7D_6808.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6808) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_00 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RA_1RE1RA_1RF0LA_1RG1RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LA_1LE1LA_1LF0RA_1LG1LB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_01 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RB_0RE0RB_1LF0LA_1LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD1LB_0LE0LB_1RF0RA_1RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_02 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1LB_1LE1LD_1RF0LC_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1RB_1RE1RD_1LF0RC_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LD_1LE0LB_0LF1LF_1RA1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RD_1RE0RB_0RF1RF_1LA1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD1LA_0RE---_1LF0RA_0LC1LA_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD1RA_0LE---_1RF0LA_0RC1RA_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1RD1LA_0RE0LA_1LF0RA_0LC---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1LD1RA_0LE0RA_1RF0LA_0RC---_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6808_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_0LE0LD_1LF---_0RF0RA_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_0RE0RD_1RF---_0LF0LA_1LG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1LG0LE_0LF0RB_1LC---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LE_1RG0RE_0RF0LB_1RC---_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6808_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1LE0RE_1LF0RD_1LA1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD---_1RE0LE_1RF0LD_1RA1RG_0RB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6808_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LE0RD_1LF0RE_1LA1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD---_1RE0LD_1RF0LE_1RA1RG_0RB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_10 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RA1LB_1LB0RE_---0RF_1LC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LA1RB_1RB0LE_---0LF_1RC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_11 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RA1RD_1LD0LE_1LB0RF_---0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RE_1LA1LD_1RD0RE_1RB0LF_---0LG_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6808_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LC_0LE1RE_1RF1LC_0RA---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RC_0RE1LE_1LF1RC_0LA---_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6808_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LC_0LE1RE_1RF1LC_0RA---_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RC_0RE1LE_1LF1RC_0LA---_0RE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG0LD_0LE1RB_1LF1RE_1LB1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RG0RD_0RE1LB_1RF1LE_1RB1RD_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_15 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RD1LB_0RA0LE_0LF0LC_---0RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1LD1RB_0LA0RE_0RF0RC_---0LG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_16 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LD0LB_1LE0LC_0LF1RD_1LG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RD0RB_1RE0RC_0RF1LD_1RG---_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_0LE0LF_0LF1RB_1RF1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_0RE0RF_0RF1LB_1LF1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6808_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG1LD_0LE1LC_1LA0LC_1RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RG1RD_0RE1RC_1RA0RC_1LA1LA_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_19 : ~halts (TM_from_str "1RB0RA_1RC0LA_0RD0LD_0LE0RE_1LF0LG_1RB1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_0LD0RD_0RE0LE_1RF0RG_1LB1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_20 : ~halts (TM_from_str "1RB0RA_1RC0LB_1RD---_1RE0LE_1LD0LF_1LE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_1LD---_1LE0RE_1RD0RF_1RE0LG_1LF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_21 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LA_1RE1LE_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD1RA_1LE1RE_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_22 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0LE1LD_1RA---_---1LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1RA_0RE1RD_1LA---_---1RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_23 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0RA1LE_0LG0LF_1LC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_0RD0LD_0LA1RE_0RG0RF_1RC0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6808_24 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0RA1LE_1LF0LE_0LD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_0RD0LD_0LA1RE_1RF0RE_0RD1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
