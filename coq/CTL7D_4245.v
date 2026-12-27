(* CTL7D_4245.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4245) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_00 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1LG_0RE0LD_1LF0RG_0LC0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1RG_0LE0RD_1RF0LG_0RC0LA_1RC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_01 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE0RG_1RA0LF_1RC0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE0LG_1LA0RF_1LC0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LD0LB_1RE0LA_0RA1RD_0RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1RD0RB_1LE0RA_0LA1LD_0LG---_1RC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA0RG_0LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_04 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LG---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RF_1LC1RD_0RG---_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LE0LD_0LE0LB_1RA1LG_0RE0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RE0RD_0RE0RB_1LA1RG_0LE0LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4245_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_1LE1LB_1LF0RC_0RD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LB0RD_1RE1RB_1RF0LC_0LD1RG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4245_07 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LG0LD_1LE0LE_1LF1LB_1RA1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RG0RD_1RE0RE_1RF1RB_1LA1LC_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_08 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_0RB0LC_0LF1RB_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LE0RD_0LB0RC_0RF1LB_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_0RF0RC_---1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_0LF0LC_---1LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_10 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RG_---0LE_0LG0LF_1RG0LB_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD0LG_---0RE_0RG0RF_1LG0RB_1LA1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_11 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LA1RD_0RE---_1LF0LE_0LG1LB_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1RA1LD_0LE---_1RF0RE_0RG1RB_1LG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_12 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RE0LD_1LB0RB_0RA1RG_1LA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LE0RD_1RB0LB_0LA1LG_1RA1RD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_13 : ~halts (TM_from_str "1RB0RC_0LC1RF_1LA1LD_0RE1LG_---1LB_1RE0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1RA1RD_0LE1RG_---1RB_1LE0LA_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_14 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD0RF_1LE0LB_1LF0LD_1RA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1RD0LF_1RE0RB_1RF0RD_1LA0RC_---0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_15 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD1LF_1RE0RD_0LB0LE_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD1RF_1LE0LD_0RB0RE_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_16 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD1RB_1LE1LF_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD1LB_1RE1RF_0RA1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_17 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_18 : ~halts (TM_from_str "1RB0RC_1LA---_0LF1LD_0RE0RF_1LC0LD_1RG0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RF1RD_0LE0LF_1RC0RD_1LG0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_19 : ~halts (TM_from_str "1RB0RC_1LA---_0RD1LC_0LE1LD_1RF0LF_1RG1LA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LD1RC_0RE1RD_1LF0RF_1LG1RA_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_20 : ~halts (TM_from_str "1RB0RC_1LA1LC_0RG1LD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0LG1RD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_21 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE0LG_1LF0LA_0LC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE0RG_1RF0RA_0RC1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_22 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RD1LC_1RE1RE_1RG1LF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LD1RC_1LE1LE_1LG1RF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_23 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE0RG_1LF0LE_1RB0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE0LG_1RF0RE_1LB0RB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4245_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF1LD_0LE---_1LA1LG_0RB1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF1RD_0RE---_1RA1RG_0LB1RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
