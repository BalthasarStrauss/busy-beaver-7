(* CTL7D_4333.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_00 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_0LE1RF_1LC1LA_1LA0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_0RE1LF_1RC1RA_1RA0LA_1RC0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4333_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LC_1LE0RF_0LA0LG_1RD0RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RC_1RE0LF_0RA0RG_1LD0LG_0RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_02 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RF_0LE---_1LF1RC_1RA0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LF_0RE---_1RF1LC_1LA0LA_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4333_03 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD---_1LE1LA_1LA0LE_0RD0RB_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD---_1RE1RA_1RA0RE_0LD0LB_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_04 : ~halts (TM_from_str "1RB1LG_1LB0RC_1RD1LA_1LE0RF_1LA0LD_0RA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0LC_1LD1RA_1RE0LF_1RA0RD_0LA0RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_05 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_1LF0RE_0RA1RD_0LA0LD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_1RF0LE_0LA1LD_0RA0RD_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4333_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RA0LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LA0RF_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_0LE0LB_1RF0RA_1LG1RC_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_0RE0RB_1LF0LA_1RG1LC_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RE0LD_1LF1RE_0LC1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_1LE0RD_1RF1LE_0RC1RA_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_11 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LG1LD_1LE0LF_1RD---_1LA0RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RG1RD_1RE0RF_1LD---_1RA0LA_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4333_12 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LF0LD_1LA1LD_1RC1RE_0RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0RF0RD_1RA1RD_1LC1LE_0LA0LC_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_1LE0LA_1RF0LE_1RF0RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1RD_1RE0RA_1LF0RE_1LF0LB_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4333_14 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LD0LC_1RE0RA_---0RF_0RB1LA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1RD0RC_1LE0LA_---0LF_0LB1RA_0RA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_15 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_0RF1LE_1RF0LD_1LD0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_0LF1RE_1LF0RD_1RD0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_16 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RA_1LE0LD_0LF0LA_1LB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LA_1RE0RD_0RF0RA_1RB1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4333_17 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RD0RD_1RE1LG_1LB1RA_1LD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_0LD0LD_1LE1RG_1RB1LA_1RD1RF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4333_18 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LA1LD_0LE1LG_1RA0LF_1LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RA1RD_0RE1RG_1LA0RF_1RE1RF_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4333_19 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RA1RD_1LE0LE_1LF1LD_1LC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_0LA1LD_1RE0RE_1RF1RD_1RC1RG_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_20 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1LB_0RA1LC_0RF1RB_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RD1RB_0LA1RC_0LF1LB_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_21 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LD1RC_1RB1LE_1LA0LD_0RG0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1RD1LC_1LB1RE_1RA0RD_0LG0LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_22 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_0RC1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_0LC1LG_1LD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RD1LB_---0RE_1RG1RC_1LB1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LD1RB_---0LE_1LG1LC_1RB1RB_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4333_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA1LD_0LC0RE_1LB0LF_0LG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA1RD_0RC0LE_1RB0RF_0RG---_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
