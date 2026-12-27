(* CTL7D_6102.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6102) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0LD_0RE1LC_0RF1RE_0LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0RD_0LE1RC_0LF1LE_0RA1LG_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_01 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_0RE0RF_1RD0RA_1LC1RF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_0LE0LF_1LD0LA_1RC1LF_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_02 : ~halts (TM_from_str "1RB---_0LC0RC_0RA0RD_1LE1RD_1LF1LG_1RF1LC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA0LD_1RE1LD_1RF1RG_1LF1RC_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1LD_0LB1LD_0RE1LA_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RE1RD_0RB1RD_0LE1RA_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_04 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LC_1LE0LD_1RF1RG_0RB1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RC_1RE0RD_1LF1LG_0LB1RF_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_05 : ~halts (TM_from_str "1RB---_0LC1LG_1LA0RD_1RE0LB_0RF1RF_1LB1RE_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RA0LD_1LE0RB_0LF1LF_1RB1LE_0LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_06 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0LD_0RE1LC_0RF1RE_1LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1RD0RD_0LE1RC_0LF1LE_1RA1LG_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_07 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1RD_1LE0RC_0RB0LF_1LD0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LG1LD_1RE0LC_0LB0RF_1RD0LA_0RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_0LE1LB_0RB0LG_1RD0RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_0RE1RB_0LB0RG_1LD0LA_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6102_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RG_0LG1LE_0RF1LF_0RB0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LG_0RG1RE_0LF1RF_0LB0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_1LB0LE_1LF0LG_0LA1RG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_1RB0RE_1RF0RG_0RA1LG_0LG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LD0LE_0LF1RA_0LG0RB_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RD0RE_0RF1LA_0RG0LB_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_12 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LB_1RE0LB_1LF1LE_0LC0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RB_1LE0RB_1RF1RE_0RC0RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_13 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RF_1LE1RA_0LE1RD_1LF1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LF_1RE1LA_0RE1LD_1RF1RG_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_0RB0LE_1LE0LF_0LG0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RA_0LB0RE_1RE0RF_0RG0LA_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_15 : ~halts (TM_from_str "1RB---_0RC0RE_1LB1LD_0LD1RA_1LE0RF_1LA0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RB1RD_0RD1LA_1RE0LF_1RA0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_16 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_17 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LF_0LD1RA_1LE1RC_0RG0RF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RF_0RD1LA_1RE1LC_0LG0LF_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_18 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RB_0LD0RA_0RF0RC_1LG1RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LB_0RD0LA_0LF0LC_1RG1LE_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_19 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_1LF0RD_1LG0RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_1RF0LD_1RG0LB_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_20 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LD0LE_0LF1RA_1LA0RB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RD0RE_0RF1LA_1RA0LB_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_21 : ~halts (TM_from_str "1RB---_0RC1LC_0RD1LF_0RE1RD_1LA0LC_1LC0LG_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD1RF_0LE1LD_1RA0RC_1RC0RG_1LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_22 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RD_1LA1RG_1LD1LF_1RC0LB_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LD_1RA1LG_1RD1RF_1LC0RB_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_23 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RD_0LE1RG_0LG0LF_1LE0RE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LD_0RE1LG_0RG0RF_1RE0LE_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6102_24 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LD_0LG1LF_0LB0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0RD_0RG1RF_0RB0RG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
