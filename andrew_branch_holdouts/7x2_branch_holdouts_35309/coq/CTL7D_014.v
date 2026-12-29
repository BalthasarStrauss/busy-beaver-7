(* CTL7D_014.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 14) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_014_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1LF_1RG1LE_1LA0LE_1RA0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_0LC0RF_1LA1RG_1RC---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_02 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_0RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD0RA_1LE0LA_0LF---_1LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF0LD_0LE1RB_0LC0RA_0RE---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RF0LD_0LE1RB_0LC0RA_0RE---_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_0LG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_014_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RF_1LE1LB_0LB0LE_1RC0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0RE_0LE---_1LF0LF_0RG1LE_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_11 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_12 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_13 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_14 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_15 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_16 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_17 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_18 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_19 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_20 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_21 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_22 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_23 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_014_24 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
