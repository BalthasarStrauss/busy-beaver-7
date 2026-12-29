(* CTL7D_6821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_00 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0LD_0RA1LE_1LA0LF_1LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0RD_0LA1RE_1RA0RF_1RG1LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_01 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RA_0RE0LE_1LF1LB_1LG1LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0RD0LA_0LE0RE_1RF1RB_1RG1RE_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1LD1LE_0RC0LF_0RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1RD1RE_0LC0RF_0LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_03 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_1LD1LE_0RC0LB_---1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_1RD1LA_1RD1RE_0LC0RB_---1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE1LC_0RF1LD_0RG---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LA_0RE1RC_0LF1RD_0LG---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_05 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD1RA_0LE1RB_---1LF_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1RD1LA_0RE1LB_---1RF_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_06 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RE1LB_1LA0RF_1RA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LE1RB_1RA0LF_1LA---_1RB1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RB0LD_1LA1LE_1LF1LG_0RB1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LB0RD_1RA1RE_1RF1RG_0LB1LC_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD0RC_1LE1LF_1RA0LF_1LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD0LC_1RE1RF_1LA0RF_1RD0RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_09 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RA1LD_0LE0LF_0RC---_0LC1LF_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LA1RD_0RE0RF_0LC---_0RC1RF_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0RA_1LA0LB_0RC1RF_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0LA_1RA0RB_0LC1LF_0LG1LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_11 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RB_1RE0LC_1RA1RF_1RG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LB_1LE0RC_1LA1LF_1LG---_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_12 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_1LD1LA_---0RF_0RD0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LE_1RD1RA_---0LF_0LD0RD_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_13 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA1RE_1RB1RD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA1LE_1LB1LD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_14 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC0LB_0RA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC0RB_0LA0LG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_15 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC0RG_0RA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC0LG_0LA1RF_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_16 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1LD---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1RD---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_17 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1LG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1RG---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6821_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1RD---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1LD---_0LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_19 : ~halts (TM_from_str "1RB1RD_1LC0LC_0LA1RA_1LE0RF_1LE1LA_---0RG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0RA1LA_1RE0LF_1RE1RA_---0LG_0LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_20 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RF1RA_1LD0RE_---0RB_0LG0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_0LF1LA_1RD0LE_---0LB_0RG0LG_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_21 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LE1RA_1LE0RF_1LC1LA_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RE1LA_1RE0LF_1RC1RA_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6821_22 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RE1LD_0RB0RG_1RA0RF_0RC---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LE1RD_0LB0LG_1LA0LF_0LC---_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6821_23 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RE1LD_0RB0RG_1RA1RF_0LD---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LE1RD_0LB0LG_1LA1LF_0RD---_0LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6821_24 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RD0LB_1LB1RA_1LD1RF_0RG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LD0RB_1RB1LA_1RD1LF_0LG0RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
