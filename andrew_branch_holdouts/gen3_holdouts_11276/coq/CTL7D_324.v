(* CTL7D_324.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 324) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD NG mir=False *)
Lemma ctld_324_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_324_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.
