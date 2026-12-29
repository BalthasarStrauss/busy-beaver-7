(* CTL7D_019.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 19) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LB1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA1RG_1LG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_019_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RG_1RE1LD_---0RA_1LB1RA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_12 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_1RE1LF_1LC0LC_1RG0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_---1LE_1RB1LE_0RA0RC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_---1LE_1RB1LE_0RA0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_019_15 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_---1LE_1RB1LE_0RA1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_019_16 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_0RE1LD_---1LA_0RA1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_17 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RC_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_18 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_19 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_20 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_019_21 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA0RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_019_22 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_23 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA1RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_019_24 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RE1LD_---0LC_0RA1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
