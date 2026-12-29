(* CTL7D_017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 17) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_017_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_02 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_03 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_04 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_06 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_07 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_10 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_13 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RD1LC_---0LB_0RF0RB_1RA1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RD1LC_---0LB_0RF0RE_1RA1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_16 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RE_1RF0LC_0LD1LA_0RA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_17 : ~halts (TM_from_str "1RB1RC_0LC---_0RF0LD_1LE0LA_1RF1LF_1LB0RG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_18 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RE_1LB0LD_0LF0RA_---0LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_19 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RE_1LB0LD_1LF0RA_---1LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_20 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RG_1RB1LD_1LF1RA_---0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_21 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_---0LB_0RF0RB_1RA1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_22 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_---0LB_0RF0RE_1RA1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_017_23 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LE1RD_1RF0RB_0LD0LB_0RA---_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_017_24 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RE_1RB1LD_0RA0RG_1LB1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
