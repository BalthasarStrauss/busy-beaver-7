(* CTL7D_1079.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1079) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_1LD0LB_1RA1RG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_1RD0RB_1LA1LG_1LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE1LA_1LB0RA_1LB0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1LE1RA_1RB0LA_1RB0RG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_02 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE0LE_1LB0RC_1LD0RB_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LG_1LE0RE_1RB0LC_1RD0LB_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_03 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_0LE0RF_1LE1LB_1RD1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LA_0RE0LF_1RE1RB_1LD1RG_0LC0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_04 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RE0LE_1RB0LD_1RG1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LE0RE_1LB0RD_1LG1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_05 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RF_1RA0LE_0LD0LF_0RG1LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD0LF_1LA0RE_0RD0RF_0LG1RF_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LB_1LE0RC_0RB0LF_0LD1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RB_1RE0LC_0LB0RF_0RD1RG_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RE0LD_1LF0RG_0LG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LE0RD_1RF0LG_0RG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_08 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0LC_1LE0RF_1LF0LE_0LG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0RC_1RE0LF_1RF0RE_0RG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_09 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LD_1RB0LG_1RC0RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RD_1LB0RG_1LC0LA_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LC_1LA1LE_1RF0LF_1RA0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RC_1RA1RE_1LF0RF_1LA0RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RF_1LE1RB_1RA1LC_1LG0LF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LF_1RE1LB_1LA1RC_1RG0RF_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF1LG_1RA0LF_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF1RG_1LA0RF_1RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LE_0RA0LD_0LD1LE_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RE_0LA0RD_0RD1RE_1LG1LF_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LF_0RA0LE_0LD1LF_0LD0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RF_0LA0RE_0RD1RF_0RD0RG_0RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_15 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LB_1RE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RB_1LE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_16 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_1LE0RE_0LF1LD_0RB0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_1RE0LE_0RF1RD_0LB0RE_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LC_0LF0RE_1RA1LC_0RG1LB_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RC_0RF0LE_1LA1RC_0LG1RB_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_18 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RC1LE_1RD0LF_1RA0LE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LC1RE_1LD0RF_1LA0RE_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0LE0LD_1RF0LF_0RB1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_0RE0RD_1LF0RF_0LB1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LF1LE_0RF0LF_1RB0LD_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RF1RE_0LF0RF_1LB0RD_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_21 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_0LE0LB_0RF0LE_0RG1LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LF_0RE0RB_0LF0RE_0LG1RB_1LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_22 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_1RB1LE_0RF0LB_1RA0LD_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_1LB1RE_0LF0RB_1LA0RD_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_23 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LF_1LE0RC_1LC0LE_0LG0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0RF_1RE0LC_1RC0RE_0RG0RE_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1079_24 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_1LB0LE_1RG0LF_1LE0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_1RB0RE_1LG0RF_1RE0RD_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
