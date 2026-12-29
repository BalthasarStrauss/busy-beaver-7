(* CTL7D_015.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 15) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_00 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_01 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_02 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LB1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_015_03 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE0RG_1RB1RF_1LG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_04 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_05 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_06 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_07 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_08 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_09 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_10 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_11 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_12 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_13 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_14 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_15 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_16 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_17 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_18 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_19 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_20 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_21 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_22 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA1RD_0RE1RG_1RB1RF_1LB1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_23 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LD1RE_---1LA_0RF0RC_1RB1RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_015_24 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LD1RE_---1LA_0RF0RD_1RB1RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
