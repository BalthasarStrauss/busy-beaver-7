(* CTL7D_070.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 70) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_00 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_01 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_02 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_03 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_04 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_05 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_06 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_07 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_08 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_09 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1LG0LF_1RD1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1RG0RF_1LD1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_10 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_11 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_13 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_14 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_16 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_17 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_18 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_19 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_20 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_22 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_23 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_070_24 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_1RG0LF_1RD1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_1LG0RF_1LD1RF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
