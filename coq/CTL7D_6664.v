(* CTL7D_6664.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6664) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_00 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1LD_1LC0LB_1RA0LE_1RG1LA_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LE1RD_1RC0RB_1LA0RE_1LG1RA_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LG0RA_0RB0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RG0LA_0LB0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LG0RA_0RB0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RG0LA_0LB0LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LC_0RE0RB_0RG0LF_1LE0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RC_0LE0LB_0LG0RF_1RE0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_05 : ~halts (TM_from_str "1RB---_0RC1LB_0RD0RG_1LD1RE_1RA0LF_1RE0LE_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0LD0LG_1RD1LE_1LA0RF_1LE0RE_0RF1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_06 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RB_1LE0LA_0LF0LD_1LG0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LB_1RE0RA_0RF0RD_1RG0RB_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RB_0RG0LE_---1LF_1LB0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LB_0LG0RE_---1RF_1RB0RF_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6664_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RA0LD_0LE0RF_0LC1LB_1RG0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LA0RD_0RE0LF_0RC1RB_1LG0LG_1RD1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_0LB0LG_0LG0RF_1LE0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_0RB0RG_0RG0LF_1RE0LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6664_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF1RC_1RC0RA_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF1LC_1LC0LA_0RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0LB0LE_0RA0LD_1LC0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0RB0RE_0LA0RD_1RC0LG_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_---1LC_1LB0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_---1RC_1RB0LA_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1LB0RE_0LF1LC_1LD0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1RB0LE_0RF1RC_1RD0LA_0LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_14 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RA_1LE1RE_0LF0RD_1RB0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0LA_1RE1LE_0RF0LD_1LB0RE_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_0RC0RC_1LF0RA_1LB0LF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_0LC0LC_1RF0LA_1RB0RF_0LE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_16 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE0RF_0LA1LD_0LG0LF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE0LF_0RA1RD_0RG0RF_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_17 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RG_1RF---_1RD1LB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD1LE_1RA0LG_1LF---_1LD1RB_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_18 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RB0LD_1LC1RD_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LB0RD_1RC1LD_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6664_19 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_1RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_1LE1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_20 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_1LA1LD_0RA0RF_0RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_1RA1RD_0LA0LF_0LG0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_21 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RF_1LB1LC_0LA0LA_1RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD1LF_1RB1RC_0RA0RA_1LD0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_22 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1LC1RE_1RF---_1RG0RA_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1RC1LE_1LF---_1LG0LA_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_23 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RG0RD_---1RE_1RF---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LG0LD_---1LE_1LF---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6664_24 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_0RB0LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RC_0LB0RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
