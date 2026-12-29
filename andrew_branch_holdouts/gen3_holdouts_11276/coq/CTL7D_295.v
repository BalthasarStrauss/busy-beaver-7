(* CTL7D_295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_0RG0RA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_0LG0LA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_295_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LC0LD_1RA1LD_1RF0RB_1LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RC0RD_1LA1RD_1LF0LB_1RG0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
