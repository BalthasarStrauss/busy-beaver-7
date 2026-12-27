(* CTL7D_5342.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5342) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0RD_1RG0LE_1LF0RC_1RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0LD_1LG0RE_1RF0LC_1LA0RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5342_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LC_1RE0LC_1RA0RB_0RA1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD1RC_1LE0RC_1LA0LB_0LA1LE_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD1LB_0RE1LE_0RA0LC_---1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LD1RB_0LE1RE_0LA0RC_---1LG_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_03 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_04 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LC_0RA1RE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RC_0LA1LE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_05 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE1LF_0RA1RE_---0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE1RF_0LA1LE_---0LG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE0LC_0RA1RE_---0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE0RC_0LA1LE_---0LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE1LF_0RA1RE_---0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE1RF_0LA1LE_---0LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5342_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RA_1RA0LE_0RG0LC_1RE---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LA_1LA0RE_0LG0RC_1LE---_1LD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_10 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LB1LB_0LG1LF_1RA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RB1RB_0RG1RF_1LA0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_11 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LB1LB_0LG1LF_1RA1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RB1RB_0RG1RF_1LA1LC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_12 : ~halts (TM_from_str "1RB0RF_1RC1RB_0LD0RG_0RA0LE_1LC1LD_1LE---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_0RD0LG_0LA0RE_1RC1RD_1RE---_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5342_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1LE1LC_1RA1LA_---1RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RC_1RE1RC_1LA1RA_---1LG_0LE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5342_14 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RF1LD_0RB0LB_1RA1LG_0RE---_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LF1RD_0LB0RB_1LA1RG_0LE---_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_15 : ~halts (TM_from_str "1RB0RG_0LC0RB_0LE0RD_1RC1RE_0RA1LF_1LC0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LB_0RE0LD_1LC1LE_0LA1RF_1RC0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5342_16 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD---_1LE1RD_0RF0LE_1LC1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD---_1RE1LD_0LF0RE_1RC1LA_0LD0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_17 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1LD_1RE0LF_1LC1LA_0RE1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0RD1RD_1LE0RF_1RC1RA_0LE1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_18 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RE1LD_1LC1RF_0RA1RE_1LC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LE1RD_1RC1LF_0LA1LE_1RC0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_19 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RF0LD_0RE1LB_1LB0LB_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LF0RD_0LE1RB_1RB0RB_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_20 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RF0LD_0RE1LB_1LB0LD_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LF0RD_0LE1RB_1RB0RD_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_21 : ~halts (TM_from_str "1RB0RG_1LC1LD_0RB1LC_1LE0LC_0RF1RB_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0LB1RC_1RE0RC_0LF1LB_0LA1LF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LE0LE_0RF1LD_0RC1RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---1LD_1RE0RE_0LF1RD_0LC1LA_1LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5342_23 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LG_1LE0RC_1LF1LE_1RA0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RG_1RE0LC_1RF1RE_1LA0RE_0RA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5342_24 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD1RG_1LE0RF_1LB0LD_0LE---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD1LG_1RE0LF_1RB0RD_0RE---_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
