(* CTL7D_325.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 325) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_325_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RE0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 10 1 12 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_10 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_11 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_12 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 30000 20000 4 0 4 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_15 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_17 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_19 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_20 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_21 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_23 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_325_24 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.
