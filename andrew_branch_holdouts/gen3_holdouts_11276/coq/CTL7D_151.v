(* CTL7D_151.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 151) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1LG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1RG0LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1RG0LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1LG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1RG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_03 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_05 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_07 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_10 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_11 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_12 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_15 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_17 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_18 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_19 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_20 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_21 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_151_24 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD1RF_0LE0LA_1LD1RE_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD1LF_0RE0RA_1RD1LE_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
