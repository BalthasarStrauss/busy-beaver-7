(* CTL7D_153.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 153) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0RG0LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0LG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0RG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0RG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_21 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_153_24 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_0LE0LA_1LD1RE_0RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_0RE0RA_1RD1LE_0LG0LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
