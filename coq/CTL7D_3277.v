(* CTL7D_3277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA1RG_0LB0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA1LG_0RB0RD_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_01 : ~halts (TM_from_str "1RB1LE_0LC---_1LF1RD_1LA1RF_1LF0LA_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RF1LD_1RA1LF_1RF0RA_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_02 : ~halts (TM_from_str "1RB1LE_0LC0LE_---1LD_0RA0RE_1RF0LF_1RG1LB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_---1RD_0LA0LE_1LF0RF_1LG1RB_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1LA1RD_0LF1LG_1RG0LF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1RA1LD_0RF1RG_1LG0RF_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_04 : ~halts (TM_from_str "1RB1LE_0LC0RG_0RD1LD_1RA0LD_1RF1RE_1RC1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_0LD1RD_1LA0RD_1LF1LE_1LC1RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_05 : ~halts (TM_from_str "1RB1LE_0LC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_06 : ~halts (TM_from_str "1RB1LE_0LC1RC_---1RD_1LA1RG_1LF0RA_1RB0LA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_---1LD_1RA1LG_1RF0LA_1LB0RA_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1LD_1LA1RF_1LA0LA_0RD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1RD_1RA1LF_1RA0RA_0LD0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_08 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LE---_1LG1RB_0RE1LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RE---_1RG1LB_0LE1RC_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_09 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RF_1LA1LG_1RC---_0RG0LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0LF_1RA1RG_1LC---_0LG0RG_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_10 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1LG_0LE---_1RB0LF_1LE0LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1RG_0RE---_1LB0RF_1RE0RG_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3277_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_1LE1RF_0LA0LF_0LC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_1RE1LF_0RA0RF_0RC0RG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3277_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD1LC_1RE0LA_1LA1RG_1RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD1RC_1LE0RA_1RA1LG_1LD1LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3277_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1LE_1LC0LF_0RD0LF_1LA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0RD1RE_1RC0RF_0LD0RF_1RA1RB_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_1LA1LD_0LD0RB_0LG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LB_1RA1RD_0RD0LB_0RG1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_15 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_1LE---_1LG0RF_1LC0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LB_1RE---_1RG0LF_1RC0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_16 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LC0LF_1LG0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RC0RF_1RG0RA_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LC0LF_1LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RC0RF_1RG0RA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_1LA1LD_0LD1LF_1LD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_1RA1RD_0RD1RF_1RD0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_19 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0LC_0LA1LF_0LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0RC_0RA1RF_0RG0RA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_20 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_0LD0LD_0RC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_0RD0RD_0LC0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_21 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA0RE_0LD0LF_1LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA0LE_0RD0RF_1RG0RA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3277_22 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LD1RD_1LA0RD_0LA1LF_0LG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0RD1LD_1RA0LD_0RA1RF_0RG---_1LC0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_23 : ~halts (TM_from_str "1RB1LE_1LB1LC_0RD1RG_1RF0RE_1LA0LF_1LA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_0LD1LG_1LF0LE_1RA0RF_1RA1RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3277_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_1LG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_1RG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
