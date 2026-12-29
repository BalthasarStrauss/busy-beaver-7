(* CTL7D_214.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 214) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0RG0RE_0LF1RB_1RC1LE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_0LG0LE_0RF1LB_1LC1RE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_18 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_22 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_214_24 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1LG0RE_0LF1RB_1RC1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD1RB_1RG0LE_0RF1LB_1LC1RE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
