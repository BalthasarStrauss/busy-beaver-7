(* CTL7D_3691.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3691) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RD1LB_1RG0RE_0RD1RF_1RB0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LD1RB_1LG0LE_0LD1LF_1LB0LB_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LB_0RF0RE_1RB0LC_1RA1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD1RB_0LF0LE_1LB0RC_1LA1LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_02 : ~halts (TM_from_str "1RB---_1LC1RB_0RG1LD_0LE0LC_0LF0LA_1LG0RB_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LG1RD_0RE0RC_0RF0RA_1RG0LB_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RD_1RG0LF_0LE0LB_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LD_1LG0RF_0RE0RB_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_04 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_1LE1LF_0LC0LE_0RC0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_1RE1RF_0RC0RE_0LC0LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA1LB_1RA0LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1RA1RB_1LA0RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_06 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LB0LE_1LF0RC_0LG1LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_0RB0RE_1RF0LC_0RG1RD_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0RD_0LE1LD_1RF0LF_0RB0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0LD_0RE1RD_1LF0RF_0LB0RG_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LB_1RA0RE_0RF0LE_1RD0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD1RB_1LA0LE_0LF0RE_1LD0RG_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LC0RA_1RF0LD_0RB1LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_0RC0LA_1LF0RD_0LB1RC_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1RE0LC_1LF0RB_0LB0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1LE0RC_1RF0LB_0RB0RF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_11 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RG_1LE0LD_1LF1LE_0LA0RC_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LG_1RE0RD_1RF1RE_0RA0LC_1LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_12 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RB_1LE1RA_1LF0LE_0LA1LG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LB_1RE1LA_1RF0RE_0RA1RG_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0LC_1LF1RE_1RD0RA_1RG0LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0RC_1RF1LE_1LD0LA_1LG0RF_1RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_14 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RF_1LB1LE_1LB0RB_1RG1RA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LF_1RB1RE_1RB0LB_1LG1LA_1LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_15 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RC_0RD0LE_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LC_0LD0RE_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_16 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RE0LE_1RB0LD_0RG1RA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LE0RE_1LB0RD_0LG1LA_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_17 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1RE0RA_1LF0RD_1LB0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_1LE0LA_1RF0LD_1RB0RG_1RF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_18 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RF_1LE1RG_1RF1LE_1RA0LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LF_1RE1LG_1LF1RE_1LA0RB_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_19 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LD_1LE0RF_1RB0LF_0RG0LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RD_1RE0LF_1LB0RF_0LG0RE_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_20 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RE_1LE0LD_0LF1LE_1RA1RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LE_1RE0RD_0RF1RE_1LA1LG_1LF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_21 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1LE1RB_1RG0LF_0RG0LE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1RE1LB_1LG0RF_0LG0RE_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_22 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_0LG0LC_0LF0LD_0LB0RA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_0RG0RC_0RF0RD_0RB0LA_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_23 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_0LG0LC_0LF0LB_1RA0LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RE_0RG0RC_0RF0RB_1LA0RA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3691_24 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LB_1RF0LC_0LC0LE_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RB_1LF0RC_0RC0RE_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
