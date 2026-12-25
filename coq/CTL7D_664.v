(* CTL7D_664.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 664) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_00 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD1RD_0RE1LG_1LA1LB_0LA1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD1LD_0LE1RG_1RA1RB_0RA1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_1RE1LG_1LE1RF_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_1LE1RG_1RE1LF_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LA_1RE0RE_1LF1RC_1LA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1LD0RA_1LE0LE_1RF1LC_1RA0RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_1LD1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_1RD1LG_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LF0RG_0RA1LB_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RF0LG_0LA1RB_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1RA1LA_1LF0RG_---1LD_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1LA1RA_1RF0LG_---1RD_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_0LE0RF_1RB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_0RE0LF_1LB1LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_0LE0RF_1RB1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_0RE0LF_1LB1LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_0LE1RA_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_0RE1LA_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD---_1RE1LA_0RF1RC_1LD1RG_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD---_1LE1RA_0LF1LC_1RD1LG_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_10 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0LE0RA_1LA1LF_0LA0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0RE0LA_1RA1RF_0RA0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LG_1RE1LF_1LD---_0LA0LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RG_1LE1RF_1RD---_0RA0RF_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_12 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RG1LD_1RE1LF_0RA0LD_0LD1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_1LG1RD_1LE1RF_0LA0RD_0RD1RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_13 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RE1LD_1LA0LF_1RF0RA_1RG0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LE1RD_1RA0RF_1LF0LA_1LG0LC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_1RB0LG_0RC0RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE---_1LB0RG_0LC0LG_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_15 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE1LD_0LC0LA_0RF1RB_0RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LE1RD_0RC0RA_0LF1LB_0LG1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_16 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RD_1LB1LA_---1RF_1RB0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1LD_1RB1RA_---1LF_1LB0LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_17 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1LA_1RF1RE_1LF0LG_0RA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1RA_1LF1LE_1RF0RG_0LA0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_18 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LA0RD_0RD1RE_1LF1RA_---0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_0RA0LD_0LD1LE_1RF1LA_---0RG_0RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_19 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LD1LD_1RA1LC_1RF0RA_---1RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RD1RD_1LA1RC_1LF0LA_---1LG_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_664_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RF_1LF1LE_1RC1RA_0RG0LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LF_1RF1RE_1LC1LA_0LG0RA_1RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_21 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LF_1RE0LA_1LD1RF_0RG0RA_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RF_1LE0RA_1RD1LF_0LG0LA_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_22 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RE_1LB1LA_1LB0RF_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LE_1RB1RA_1RB0LF_1LG---_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_23 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RF_1LB0LE_1LA0RC_1RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LF_1RB0RE_1RA0LC_1LE1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_664_24 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1RE_1RB1LC_1LF1RG_---0RA_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA1LE_1LB1RC_1RF1LG_---0LA_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
