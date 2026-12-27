(* CTL7D_5382.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5382) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5382_01 : ~halts (TM_from_str "1RB1LG_1LC0RG_0RA1RD_1RC1LE_0RF0LF_0LD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_0LA1LD_1LC1RE_0LF0RF_0RD0RA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_02 : ~halts (TM_from_str "1RB1LG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LA1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RA1RA_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_03 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_0RG0LE_1LE0LF_1RD1LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_0LG0RE_1RE0RF_1LD1RF_1RB0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5382_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0RE0LD_1RF1RB_1LA1RE_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0LE0RD_1LF1LB_1RA1LE_0LG1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5382_05 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0RE0LD_1RF1RB_1LA1RE_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0LE0RD_1LF1LB_1RA1LE_1RD1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5382_06 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0RE0LD_1RF1RB_1LA1RE_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0LE0RD_1LF1LB_1RA1LE_1RD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_07 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LB_1LE0LD_0RA0LG_0LA1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1RD1RB_1RE0RD_0LA0RG_0RA1LE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RE_1LE1LD_0RA1LF_0LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LE_1RE1RD_0LA1RF_0RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RD_1LE1LD_0RA1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LD_1RE1RD_0LA1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RD_1LE1LD_0RA1LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LD_1RE1RD_0LA1RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_11 : ~halts (TM_from_str "1RB1RA_0RC1LF_1LC1RD_---0LE_0LF1LE_1RA0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1RC1LD_---0RE_0RF1RE_1LA0LG_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LA_0LE1LD_1LF1LD_0RA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0RA_0RE1RD_1RF1RD_0LA---_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_13 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD0RG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD0LG_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_14 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD1LG_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_15 : ~halts (TM_from_str "1RB1RA_1LC---_0RE0LD_1LC0LA_0RF1RE_1RD1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_0LE0RD_1RC0RA_0LF1LE_1LD1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_16 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA1RD_1LE1RE_0RF1LB_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0LA1LD_1RE1LE_0LF1RB_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_0RE1LG_1RF1RE_---0RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RC_0LE1RG_1LF1LE_---0LA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA0LB_1RA1RD_0LG1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA0RB_1LA1LD_0RG1RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LG0LD_1RA0LB_0LF1RD_0RD---_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RG0RD_1LA0RB_0RF1LD_0LD---_0RF1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5382_20 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RD1LC_0LF0LE_0LA1LD_0LG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LD1RC_0RF0RE_0RA1RD_0RG---_1RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_21 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RE1LD_1LA0LF_---0RA_0LG0LA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LE1RD_1RA0RF_---0LA_0RG0RA_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_22 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_0RB1LF_0RD0RA_1LB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_0LB1RF_0LD0LA_1RB1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5382_23 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD1LE_---0LC_1LF1RG_0RA0LE_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD1RE_---0RC_1RF1LG_0LA0RE_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5382_24 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_1RF1LE_1LG1LD_---0LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LF_1LF1RE_1RG1RD_---0RD_0LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
