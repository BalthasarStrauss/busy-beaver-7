(* CTL7D_012.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 12) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_00 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RB0RB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_01 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_02 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_03 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_04 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_05 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_06 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1LG_1LE0LB_0LF0LC_1RG0RB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_07 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LA_1LE1RG_1LF0LE_1RB0RB_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1RE0RE_1RF0RG_0LB1LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1RE0RE_1RF0RG_0LB1LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_10 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1RD_0RA0RE_1RF0RC_1LB1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB0LG_0RC0RB_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB0LG_0RC1RD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB0LG_0RC1RF_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB0LG_0RC1RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_012_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LE0LA_1RB1LF_0RC1RG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD1LG_0RG1RF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_22 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_23 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RD_1LE1RF_1RG0LD_0LE0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_012_24 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG1LD_0LE1RD_1LA0RB_0RD0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.
