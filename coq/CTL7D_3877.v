(* CTL7D_3877.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3877) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_00 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE1RA_1LE1LA_1LF---_0LB1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RE1LA_1RE1RA_1RF---_0RB1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RA1LC_1LE1RD_1LF0LA_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LA1RC_1RE1LD_1RF0RA_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC1LG_1LC0RF_0LA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC1RG_1RC0LF_0RA1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1RE1LG_---0RA_1LC1RD_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1RD_1LE1RG_---0LA_1RC1LD_0RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_04 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1RE0LE_0RF1LC_1LG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1LE0RE_0LF1RC_1RG1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_05 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LE1RD_0LE0RB_---1LF_0LA0LG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RE1LD_0RE0LB_---1RF_0RA0RG_0LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RC0LD_1RE0LF_0LA---_1RG1LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0LC0RD_1LE0RF_0RA---_1LG1RC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_07 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RC_1RF0RB_1LA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LC_1LF0LB_1RA1LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_08 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RG_1RE0LA_1LE1LB_1RD0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LG_1LE0RA_1RE1RB_1LD0RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_09 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---1LE_1RF0LE_0LD0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---1RE_1LF0RE_0RD0LG_0LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_10 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD1LC_1RE1LF_1LC0LF_---1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD1RC_1LE1RF_1RC0RF_---1RG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_11 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0LE_1RE0LA_1RF1RC_0LG---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0RE_1LE0RA_1LF1LC_0RG---_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD1RD_1LE0LA_0LA0LC_1LG1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD1LD_1RE0RA_0RA0RC_1RG1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_13 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RA_---1LE_1RF0LF_1LB1LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LA_---1RE_1LF0RF_1RB1RE_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RD_1LG0LE_1RF0LB_0RF1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LD_1RG0RE_1LF0RB_0LF1LB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_15 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_---0LE_1RF0LB_0RG1RC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_---0RE_1LF0RB_0LG1LC_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_16 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RG_1RA1LE_0LF0LB_0RB---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RB0LG_1LA1RE_0RF0RB_0LB---_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_18 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0LG_0LA0LA_0RD1LF_1RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0RG_0RA0RA_0LD1RF_1LG0RC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_19 : ~halts (TM_from_str "1RB1LA_1RC1LF_1LD1RE_1LA0LC_0RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1RD1LE_1RA0RC_0LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_20 : ~halts (TM_from_str "1RB1LB_0LB1LC_0LD1RA_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1RC_0RD1LA_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_21 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RD0LB_1RA0LE_1RF---_1RF1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0LD0RB_1LA0RE_1LF---_1LF1LG_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_22 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD0LC_0RE0RG_1RA1RF_1RD---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_1LD0RC_0LE0LG_1LA1LF_1LD---_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_23 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1LE0LF_0RF1RF_0LA1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1RE0RF_0LF1LF_0RA1LE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3877_24 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LE0RF_0RG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RE0LF_0LG1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
