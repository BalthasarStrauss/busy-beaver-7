(* CTL7D_018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 18) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_13 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_018_15 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_16 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_17 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_18 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_19 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_20 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_21 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_22 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_23 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_018_24 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
