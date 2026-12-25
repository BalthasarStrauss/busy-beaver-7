(* CTL7D_467.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 467) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD---_1LE1LA_1RF0RA_1LD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD---_1RE1RA_1LF0LA_1RD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD---_1LE1LF_1LA0LD_1LA1LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD---_1RE1RF_1RA0RD_1RA1RG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LG_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0RG_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_467_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1RE0LA_1LF1LD_1LD0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_1LE0RA_1RF1RD_1RD0RE_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE1RC_0LA0LE_1LE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LB_1RE1LC_0RA0RE_1RE0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LE0LD_1RE0RA_1LD1LF_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RE0RD_1LE0LA_1RD1RF_1LG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1LA0RE_1LE1LF_1LD0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_1RA0LE_1RE1RF_1RD0RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1RE1LD_0RG1LF_1RD0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_1LE1RD_0LG1RF_1LD0RD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0RA0LE_---0LC_1LA1LF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LA_0LA0RE_---0RC_1RA1RF_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0LF0LE_0LA0LD_1LA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0RF0RE_0RA0RD_1RA0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0LF0LE_0LA0LD_1LA1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0RF0RE_0RA0RD_1RA1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RF_0LE0LD_1LB0RC_0RA---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LF_0RE0RD_1RB0LC_0LA---_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD---_1LE1LA_1RF0RA_1LD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD---_1RE1RA_1LF0LA_1RD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_16 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LB_1LE0RB_1RC0LA_0RF1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0RB_1RE0LB_1LC0RA_0LF1RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_17 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LE_1RE1RD_1LF0RA_1RE0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0RE_1LE1LD_1RF0LA_1LE0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RA_1RE1LF_0LD---_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LA_1LE1RF_0RD---_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RA_1RE1RC_1LA1LE_---1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LA_1LE1LC_1RA1RE_---1RG_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_467_20 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1LE_0LC0RA_1RF0LE_1RD1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD1RE_0RC0LA_1LF0RE_1LD1LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_21 : ~halts (TM_from_str "1RB0LG_0LB1LC_0LD1LC_1RE1LA_0RF0LC_1LA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_0RD1RC_1LE1RA_0LF0RC_1RA0LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_467_22 : ~halts (TM_from_str "1RB0LG_0LB1LC_0RD1RF_1RE0LE_1LA1LE_---0RC_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_0LD1LF_1LE0RE_1RA1RE_---0LC_0RE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_23 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_467_24 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
