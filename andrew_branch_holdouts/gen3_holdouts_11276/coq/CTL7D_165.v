(* CTL7D_165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_15 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_16 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_17 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_18 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_19 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_20 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_21 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_0RG0RB_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_0LG0LB_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_22 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_23 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_165_24 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
