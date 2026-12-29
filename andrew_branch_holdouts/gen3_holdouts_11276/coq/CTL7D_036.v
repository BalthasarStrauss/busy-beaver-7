(* CTL7D_036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 36) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_036_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_15 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_16 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_17 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_18 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_036_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RC1LD_1LA1LD_1RG0RF_1LA1RF_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LC1RD_1RA1RD_1LG0LF_1RA1LF_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
