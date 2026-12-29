(* CTL7D_013.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 13) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_013_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG1LD_0LE1RD_1LA0RB_0RD1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LC_1RA0RF_1LA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LC0LD_1LA1LF_1RA0RG_0LC---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_03 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1LE_1RE1LF_1LC0LC_1RG0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LD_0RE1LG_1RA0LF_1LA1RD_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LD_0RE1LG_1RA0LF_1LA1RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_0RE0LA_0LF---_1LA1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_1RE1LF_1LC0LC_1RG0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_08 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RB_1LE---_0LF1LE_1RG0LB_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_09 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0RB_1RE---_0LF1LE_1RG0LB_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LE_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_11 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1RF_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA0LF_0RC0RB_1RB---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA0LF_0RC1RD_1RB---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA0LF_0RC1RE_1RB---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA0LF_0RC1RG_1RB---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC0RB_0LD---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_17 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC0RB_0LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC1RD_0LD---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA0LD_1LA1LF_0RC1RD_0LD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_20 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_1RE0LA_1LA0RE_0RD1LF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_21 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD0RE_1LB0LD_0RA1RF_0RG---_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_013_22 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD0RE_1LB0LD_0RA1RF_0RG---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_23 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_013_24 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE0LB_0LA0LC_0RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.
