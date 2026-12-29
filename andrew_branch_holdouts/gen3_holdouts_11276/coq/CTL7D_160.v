(* CTL7D_160.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 160) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_00 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1LD0LA_1LD1RE_1RG0RA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1RD0RA_1RD1LE_1LG0LA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_15 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_16 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_17 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_18 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_19 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_20 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_22 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_23 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0LG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0RG0LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_160_24 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_0RC0RA_1LF0LC_0LG0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
