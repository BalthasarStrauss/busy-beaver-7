(* CTL7D_4324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_00 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_1LA0LD_1RC1LA_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LA_1RA0RD_1LC1RA_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1RA_1RE0RA_1LA---_1LC0LG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD1LA_1LE0LA_1RA---_1RC0RG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_02 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD1RG_1RE1RB_0LB1LE_1RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD1LG_1LE1LB_0RB1RE_1LE0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4324_03 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_0RE1RD_1LF0RA_1LG0LB_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_0LE1LD_1RF0LA_1RG0RB_0RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LA_0RB1LE_---1LA_1RG0LC_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RA_0LB1RE_---1RA_1LG0RC_0LG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD0LF_1RA1RE_1LA1RG_0LE0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD0RF_1LA1LE_1RA1LG_0RE0LB_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_06 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LE1LA_---0LB_0RF1RE_1LG1RF_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1RE1RA_---0RB_0LF1LE_1RG1LF_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_07 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RA1LE_---0LF_0RB0LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_1LA1RE_---0RF_0LB0RD_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_08 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RA1LE_---0LF_1RG0LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_1LA1RE_---0RF_1LG0RD_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4324_09 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF0LB_1LA0LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF0RB_1RA0RF_1LE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4324_10 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF1RB_1LA0LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF1LB_1RA0RF_1LE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4324_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RB_1RE1LG_1LF0RF_0LA0LF_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LB_1LE1RG_1RF0LF_0RA0RF_1LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_12 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD0RF_1RE0RA_1LF1LB_0LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_0LD0LF_1LE0LA_1RF1RB_0RA0RE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0RD_---0LC_1RF1LA_1LD1RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0LD_---0RC_1LF1RA_1RD1LA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF1LD_1RE0LC_---1RD_1RG1LF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF1RD_1LE0RC_---1LD_1LG1RF_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_15 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE1LD_1LA0LC_0LA1RF_1LA1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE1RD_1RA0RC_0RA1LF_1RA1LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_16 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0LD_0LE1LD_1RC1LA_1RA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0RD_0RE1RD_1LC1RA_1LA0RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_17 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1RA1LE_0LA0RD_1RE1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1LA1RE_0RA0LD_1LE1RF_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_18 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_0LE1LE_0RA0LD_1RC1RE_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_0RE1RE_0LA0RD_1LC1LE_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_19 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD---_1LG1RE_1RF1RD_1RD0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD---_1RG1LE_1LF1LD_1LD0LA_0RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LG1LE_---1LF_0RG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RG1RE_---1RF_0LG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4324_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0RA1LE_---1LF_1RE0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0LA1RE_---1RF_1LE0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4324_22 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_1RF0RF_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_1LF0LF_0LG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4324_23 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_1RF0RG_1LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_1LF0LG_1RE---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4324_24 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_1LA0LD_0RF0RG_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_1RA0RD_0LF0LG_1RG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
