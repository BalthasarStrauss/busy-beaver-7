(* CTL7D_5367.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5367) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5367_00 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LE_1LC0RA_1LC1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RE_1RC0LA_1RC1RE_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5367_01 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LE_1LC0RA_1LC1LE_0RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD0RE_1RC0LA_1RC1RE_0LG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_02 : ~halts (TM_from_str "1RB1RF_1RC0RF_0RD0RB_0LE---_1LF0LG_1RG0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0LD0LB_0RE---_1RF0RG_1LG0RE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5367_03 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LC0LD_1LE0LB_1RA0LB_0RE---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RC0RD_1RE0RB_1LA0RB_0LE---_0LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_04 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RF1LA_---1RE_0RC0LB_1RA1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LF1RA_---1LE_0LC0RB_1LA1LD_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5367_05 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RB1LD_1LC0LC_0RF1RA_---1RD_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LB1RD_1RC0RC_0LF1LA_---1LD_0LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5367_06 : ~halts (TM_from_str "1RB1RG_0RC---_0LD0RF_1LE1LD_0LA0LD_0RE0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD0LF_1RE1RD_0RA0RD_0LE0RA_1LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_07 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1LE1LD_1RC1LF_0RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LA_1RE1RD_1LC1RF_0LB0LG_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_08 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0LF_0LD0LE_1RA1LA_1LF1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0RF_0RD0RE_1LA1RA_1RF1RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_09 : ~halts (TM_from_str "1RB1RG_1LC---_0RG0LD_1LE0RA_1LF0RF_1LC1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LG0RD_1RE0LA_1RF0LF_1RC1RD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE1LD_0LC0LB_0RF1RC_1RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LE1RD_0RC0RB_0LF1LC_1LA1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1RD_1LE0LE_1RF1LA_1RA0RC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1LD_1RE0RE_1LF1RA_1LA0LC_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5367_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1RD_1LE0LE_1RB1LD_0RC1RA_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1LD_1RE0RE_1LB1RD_0LC1LA_0LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_14 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LE1RD_1RB0RB_1LF1LC_0RA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RE1LD_1LB0LB_1RF1RC_0LA---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5367_15 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA0RD_1RF0LE_1LD1LB_---1RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA0LD_1LF0RE_1RD1RB_---1LE_1LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_16 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RD_0RF1LB_0LD1LC_0LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LD_0LF1RB_0RD1RC_0RC0LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5367_17 : ~halts (TM_from_str "1RB1RG_1RC0LG_1RD0LE_1LC1RF_1LC1LE_---0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1LD0RE_1RC1LF_1RC1RE_---0LA_1LF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_18 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LB0RB_1RE0LF_1LF0RA_1LD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RB0LB_1LE0RF_1RF0LA_1RD0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_19 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD---_0LB1LE_1LA1LD_1RA0RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD---_0RB1RE_1RA1RD_1LA0LA_1LF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5367_20 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RE_1LF0LC_1LD1RB_0RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LE_1RF0RC_1RD1LB_0LA0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
