(* CTL7D_4146.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4146) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1RE1LG_1LF1LE_1RA0LE_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1LE1RG_1RF1RE_1LA0RE_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1LE0RB_1RF0LG_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1RE0LB_1LF0RG_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_02 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0LF_1RE0RG_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0RF_1LE0LG_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4146_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RF_1LA0RE_0LC---_0RG1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LF_1RA0LE_0RC---_0LG1LG_0LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RG_---0LE_1RG1LF_1LE0LA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1LG_---0RE_1LG1RF_1RE0RA_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_05 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LF_1RE1RG_1LC1LE_0RD0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RF_1LE1LG_1RC1RE_0LD0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_06 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_07 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_08 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD0LC_1LE1RG_0RE1RF_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD0RC_1RE1LG_0LE1LF_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_09 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1LA0LD_1RF0RG_1RC1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_1RA0RD_1LF0LG_1LC1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0LC_1LE0RE_1LF1LF_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD0RC_1RE0LE_1RF1RF_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_11 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_12 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD0LE_1RE1RA_0LF0LE_1LC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0LD0RE_1LE1LA_0RF0RE_1RC1RF_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_13 : ~halts (TM_from_str "1RB1RB_0RC0LA_1RD0LD_1RE0LG_1LF0LB_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RA_1LD0RD_1LE0RG_1RF0RB_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RB1LD_1RE0LC_0RF0LE_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1LB1RD_1LE0RC_0LF0RE_1LA---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_15 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LG_1RA1LF_0LC0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RG_1LA1RF_0RC0LG_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_16 : ~halts (TM_from_str "1RB1RC_0LC---_1LC1RD_1LE0RA_1RC1LF_0LE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC1LD_1RE0LA_1LC1RF_0RE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_17 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF0LD_0RE1LG_1LB---_0LF0RA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_1LF0RD_0LE1RG_1RB---_0RF0LA_1LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_18 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1LF---_0RA1RF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1RF---_0LA1LF_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_19 : ~halts (TM_from_str "1RB1RC_0RC0RB_1LD0LG_0LA0LE_0LF---_0RA0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_1RD0RG_0RA0RE_0RF---_0LA0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_20 : ~halts (TM_from_str "1RB1RC_0RC0RC_1LD0RF_1RE0LF_0LD1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LC_1RD0LF_1LE0RF_0RD1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_21 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RF_0LE1LE_0LF0LD_1RA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LF_0RE1RE_0RF0RD_1LA0LC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_22 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LF_0RF1RA_1LG1RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RF_0LF1LA_1RG1LF_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_23 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_0LE1LC_1RA0LF_1RB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_0RE1RC_1LA0RF_1LB1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4146_24 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RG0RD_1LE1RB_1LF0LF_0LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_0LG0LD_1RE1LB_1RF0RF_0RA0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
