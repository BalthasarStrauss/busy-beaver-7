(* CTL7D_016.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 16) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_016_00 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LD1RE_---1LA_0RF1RD_1RB1RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_01 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RE_1RG0LC_0LF1RF_0LC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_02 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_03 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_04 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_05 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RG_1RB1RE_1LF1RD_---0LC_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 1 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_016_07 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RA1LB_1RE0RA_1RF0RD_0RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 3 16 (2%nat :: 3%nat :: 4%nat :: nil) 2%nat 1%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_08 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0LB1LE_1LF1LD_0LG0LA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_09 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0LB1LE_1LF1LD_0LG1LA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_10 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RC_0LB1LA_---1LF_0LG0LA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA0LA_0RF1RG_1RA0LD_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_15 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_17 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_18 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_19 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_21 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_22 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_0RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_23 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_016_24 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_0RC1RF_1RG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.
