(* CTL7D_053.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 53) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_00 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_1RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_1LG1LD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_1RG1RD_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_1LG1LD_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_02 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_04 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_05 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_06 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_07 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_08 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_09 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_10 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_11 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_12 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_13 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_14 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_15 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_16 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_17 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_18 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_19 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_20 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_21 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_22 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_23 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_053_24 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LC_1RE1LF_1RF0RE_1LC0LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
