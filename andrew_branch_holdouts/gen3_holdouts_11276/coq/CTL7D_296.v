(* CTL7D_296.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 296) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_296_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1LG0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
