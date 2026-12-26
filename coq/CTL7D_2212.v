(* CTL7D_2212.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LE_1LC0RE_1LF0LF_1RG0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RE_1RC0LE_1RF0RF_1LG0RE_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_1RE0LD_0LF1RF_1RG1LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RA_1LE0RD_0RF1LF_1LG1RD_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LE0LC_1LA1LF_0LA0RD_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RE0RC_1RA1RF_0RA0LD_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RG_0LE0LD_1RF0RB_1RE1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LG_0RE0RD_1LF0LB_1LE1RG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_04 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE0LB_1RF1RC_1LC0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE0RB_1LF1LC_1RC0RG_0RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_05 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0LG_1RE1LF_1LF0RA_0LC0LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD0RG_1LE1RF_1RF0LA_0RC0RE_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_06 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RD_0LE1RG_1RA0LF_0LE0LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LD_0RE1LG_1LA0RF_0RE0RC_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_07 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_1LE0LE_1RB0LD_0LC0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_1RE0RE_1LB0RD_0RC0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_08 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE1LD_1LA0LD_0RD1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LB_1RE1RD_1RA0RD_0LD1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2212_09 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LF_1RE0LE_1LC0RA_1LD1LC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RF_1LE0RE_1RC0LA_1RD1RC_0RE1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_10 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LE1RA_0LF0LE_1LC0RD_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RE1LA_0RF0RE_1RC0LD_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_11 : ~halts (TM_from_str "1RB---_0RC1RG_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_12 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1LF_0RE0LA_1LG0RF_1LC1RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD1RF_0LE0RA_1RG0LF_1RC1LE_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_13 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE0RF_1LB0LC_1LE1RG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE0LF_1RB0RC_1RE1LG_0LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_14 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1RD_1RF1LE_1LB0LE_1RG1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RD1LD_1LF1RE_1RB0RE_1LG1RF_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_15 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE1LD_1LB0RF_0RA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE1RD_1RB0LF_0LA1LG_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_16 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB1LD_0RG0RF_1RC0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RD_0RB1RD_0LG0LF_1LC0RB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_17 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1RC_1LE0LF_1LF0LF_0LG1LB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD1LC_1RE0RF_1RF0RF_0RG1RB_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_18 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0RG_0RA1RB_0LD1RC_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0LG_0LA1LB_0RD1LC_0RG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_19 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LC_1RE0LB_0RF0RD_0LG0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD0RC_1LE0RB_0LF0LD_0RG0LG_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_20 : ~halts (TM_from_str "1RB---_1LC0LG_0RD1LB_1RA1RE_1LC1RF_1LF0RD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LD1RB_1LA1LE_1RC1LF_1RF0LD_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_21 : ~halts (TM_from_str "1RB---_1LC0RA_1RC0RD_1RE1LC_1LF0RB_0LC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LC0LD_1LE1RC_1RF0LB_0RC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_22 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LB_1RE0LC_0RD1RF_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RB_1LE0RC_0LD1LF_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_23 : ~halts (TM_from_str "1RB---_1LC0RC_1RC0LD_1LE0RA_1LF0LA_0LG1LE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LC0RD_1RE0LA_1RF0RA_0RG1RE_1RA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2212_24 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0LD_1RA0LE_0LF0LG_1RF0RB_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE0RD_1LA0RE_0RF0RG_1LF0LB_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
