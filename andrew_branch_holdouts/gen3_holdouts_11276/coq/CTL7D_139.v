(* CTL7D_139.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 139) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1LG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1RG0LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_15 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_16 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_20 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_22 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_23 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_139_24 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_1LD0LA_1RF0RC_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD1LC_1RD0RA_1LF0LC_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
