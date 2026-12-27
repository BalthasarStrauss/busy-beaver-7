(* CTL7D_4602.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4602) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_01 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LG1LA_---1RE_0RF0LG_0RG0RE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RG1RA_---1LE_0LF0RG_0LG0LE_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_02 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RA_1LE0LE_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LA_1RE0RE_0LF0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1RC_1LD1LE_1RC1RF_0LG0RA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LD1LC_1RD1RE_1LC1LF_0RG0LA_0LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4602_04 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0LC_1RE1RA_1LF1RD_1LC1LF_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0RC_1LE1LA_1RF1LD_1RC1RF_1RG1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0RF_0LC0LE_1RA1RB_1LC0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0LF_0RC0RE_1LA1LB_1RC0LF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_06 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD---_1LD0LE_0RF0LG_0RA1RD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD---_1RD0RE_0LF0RG_0LA1LD_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD1RC_1LE1RA_0RB0LE_---1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD1LC_1RE1LA_0LB0RE_---1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_08 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RF_0RE---_1LA0LB_0RG1RC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LF_0LE---_1RA0RB_0LG1LC_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_09 : ~halts (TM_from_str "1RB1LB_1LC0LC_0RD1LB_1RF1RE_---0RF_0RA0LG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_0LD1RB_1LF1LE_---0LF_0LA0RG_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_1LE0LG_0RB1RE_---0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_1RE0RG_0LB1LE_---0RA_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0LF_0RE1LG_1LF1RE_0LB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0RF_0LE1RG_1RF1LE_0RB1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_12 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LA_1LE0RD_1RF0LG_1RC1RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RA_1RE0LD_1LF0RG_1LC1LF_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG1LD_0LE0LA_1LA0LE_1LA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG1RD_0RE0RA_1RA0RE_1RA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4602_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_0RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RA0RF_0LA1RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_15 : ~halts (TM_from_str "1RB1LD_0RC0RD_0RD---_1RE0LG_1RF1LE_0LD0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_0LD---_1LE0RG_1LF1RE_0RD0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RG_1LA0LA_0RF1RB_1LC---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LG_1RA0RA_0LF1LB_1RC---_0RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_17 : ~halts (TM_from_str "1RB1LD_1RC0RD_0RD---_1RE0LG_1RF1LE_0LD0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0LD---_1LE0RG_1LF1RE_0RD0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_0LA0LE_1LG1LA_1LE1RF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_0RA0RE_1RG1RA_1RE1LF_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD---_1RF1LE_0LG0LD_1LD0RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD---_1LF1RE_0RG0RD_1RD0LA_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4602_20 : ~halts (TM_from_str "1RB1LE_0LC---_1LE0LD_0LE0LC_0RF1LA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RE0RD_0RE0RC_0LF1RA_1RC0LG_1LF1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA0LF_1RC0LD_1RG1LF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA0RF_1LC0RD_1LG1RF_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4602_22 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA0RB_1RE0LG_0RB0LB_---0LC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA0LB_1LE0RG_0LB0RB_---0RC_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4602_23 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RG_0LD1RE_1RF0RG_0RB0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LG_0RD1LE_1LF0LG_0LB0LF_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4602_24 : ~halts (TM_from_str "1RB1LF_1LC---_1LE1RD_1RG0RC_1LA0LE_1LG0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RE1LD_1LG0LC_1RA0RE_1RG0LG_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
