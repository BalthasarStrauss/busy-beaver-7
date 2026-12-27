(* CTL7D_3202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_00 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RA_0LE0LA_1LF---_0LA0LF_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LA_0RE0RA_1RF---_0RA0RF_0RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_01 : ~halts (TM_from_str "1RB1LG_1LC0LC_1LD1LB_0RE1RF_---1RF_1LC1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1RD1RB_0LE1LF_---1LF_1RC1LG_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_02 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_0RB1LC_0LF0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_0LB1RC_0RF0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_03 : ~halts (TM_from_str "1RB1LG_1LC1LD_---0LD_1RE0LE_1RF1LC_1LA0LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_---0RD_1LE0RE_1LF1RC_1RA0RG_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_04 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA0RD_1LE1RD_0LC1LF_1LA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA0LD_1RE1LD_0RC1RF_1RA1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LG1LD_1RE1LF_---0RB_0RC0LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RG1RD_1LE1RF_---0LB_0LC0RE_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_06 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD0RF_0RE0LA_1LF0LC_1LA---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_0LD0LF_0LE0RA_1RF0RC_1RA---_1RC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3202_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RA_1LE0LF_1RD0LD_1LD1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0LA_1RE0RF_1LD0RD_1RD1RA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3202_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LE_0LC0RE_1LA1LF_0RG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RE_0RC0LE_1RA1RF_0LG---_0LC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_09 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1LA_1RE0LD_1RE0RF_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1RA_1LE0RD_1LE0LF_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_10 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_11 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RG_1LE0LE_1RF0LD_1LE1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LG_1RE0RE_1LF0RD_1RE1RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_12 : ~halts (TM_from_str "1RB1RA_0RC1RE_0LD---_0LE0LF_1RG1RF_1LE1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0RD---_0RE0RF_1LG1LF_1RE1RD_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_13 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_14 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA1LD_1LE1LF_1LB1LE_0RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA1RD_1RE1RF_1RB1RE_0LA0RD_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LF0LD_1RA0LF_0RC1RG_1RD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RF0RD_1LA0RF_0LC1LG_1LD0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_0LE0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_0RE0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG0LD_1LA0LC_1RF1RG_1LA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG0RD_1RA0RC_1LF1LG_1RA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_18 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0LD_1LE0LE_1RF0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0RD_1RE0RE_1LF0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_19 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_0RA---_0LF0RA_1LB0LG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RB_0LA---_0RF0LA_1RB0RG_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_20 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1LA0RC_1RG---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1RA0LC_1LG---_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_21 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_22 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD0LC_1LE1RG_1LF1RA_1RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD0RC_1RE1LG_1RF1LA_1LA1RC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_23 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_0LF0LE_---0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LA_0RF0RE_---0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3202_24 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RE_1RF0LE_0RA1LF_0LD0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LE_1LF0RE_0LA1RF_0RD0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
