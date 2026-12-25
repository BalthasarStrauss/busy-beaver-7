(* CTL7D_899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_00 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RG_1LB0RG_0LB0LF_1LE0LE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1LG_1RB0LG_0RB0RF_1RE0RE_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RC_0RG0LE_0LD0LF_1LB0LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LC_0LG0RE_0RD0RF_1RB0RA_1RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_02 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_1LG0RE_1RF0RC_0LE0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_1RG0LE_1LF0LC_0RE0LA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_03 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RE_1LB1RA_1LF1RC_1RA1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LE_1RB1LA_1RF1LC_1LA1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1LG0RE_1RC1RF_0RD0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1RG0LE_1LC1LF_0LD0LA_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_05 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_0LD1RE_1LF1LG_1LB0LE_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_0RD1LE_1RF1RG_1RB0RE_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_1LE1RB_1LF0LE_0LG0LC_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_1RE1LB_1RF0RE_0RG0RC_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1RE0LD_1LF0RG_0LG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1LE0RD_1RF0LG_0RG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_08 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LG_1RA1LE_0RB1LF_1RC1LD_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RG_1LA1RE_0LB1RF_1LC1RD_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RB0LE_1LF0LE_0LC0RE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LG_1LB0RE_1RF0RE_0RC0LE_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_10 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RA_1LE1RF_0RC0LF_0LG0LE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LA_1RE1LF_0LC0RF_0RG0RE_1RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_11 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1RG_0LE0RE_1RG0LF_1LD1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD1LG_0RE0LE_1LG0RF_1RD1RE_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_0LE0LD_0RF0LC_1RF0RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RB_0RE0RD_0LF0RC_1LF0LA_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RE_1LE1RA_1LF1RC_1LG1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LE_1RE1LA_1RF1LC_1RG1RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LC_1RE0LF_1LD1RA_0LC1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RC_1LE0RF_1RD1LA_0RC1RG_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_15 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RC_1LE1RD_0LB1LF_1RE1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LC_1RE1LD_0RB1RF_1LE1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_16 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LB_1RE0LC_1LD1RF_1RF1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RB_1LE0RC_1RD1LF_1LF1LG_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_17 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_1RE0LD_0LB0LC_1RG0LF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_1LE0RD_0RB0RC_1LG0RF_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_18 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LF_1RG1RE_0LB1LF_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RF_1LG1LE_0RB1RF_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_19 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_1RF0LE_1RB1LF_0LB0LD_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_1LF0RE_1LB1RF_0RB0RD_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_20 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1RB0LD_0RG1RA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1LB0RD_0LG1LA_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_21 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RG1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LG1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_22 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LE0LE_1RB0LF_1RE0LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1RE0RE_1LB0RF_1LE0RE_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_23 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RF0LE_1RB0LD_1LB1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LF0RE_1LB0RD_1RB1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_899_24 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RD_1LE0RG_0LF0LG_1RD0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LD_1RE0LG_0RF0RG_1LD0LD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
