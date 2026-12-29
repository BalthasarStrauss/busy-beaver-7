(* CTL7D_213.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 213) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0LF1RB_1RC1LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0RG0LE_0RF1LB_1LC1RE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_18 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_22 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_213_24 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
