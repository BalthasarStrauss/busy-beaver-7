(* CTL7D_1376.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1376) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RG0LD_1RE1LG_1RF1RA_1LB1RD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LG0RD_1LE1RG_1LF1LA_1RB1LD_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_01 : ~halts (TM_from_str "1RB---_0LC0LB_1LD1LC_0RE1RF_1RF1LE_1RG1RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RD1RC_0LE1LF_1LF1RE_1LG1LD_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_0RC1RD_1LF1LE_1RD1LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_0LC1LD_1RF1RE_1LD1RB_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_03 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF1LG_0LG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF1RG_0RG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_04 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0RG_0LE0LG_1LF0LB_0LA1LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD0LG_0RE0RG_1RF0RB_0RA1RE_1LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_05 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_0LD0RA_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_0RD0LA_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_0LA1LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_0RA1RG_1RG1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB1LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1376_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LE0RG_0LF1RF_0LB0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LB_1RE0LG_0RF1LF_0RB0RG_1LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE1RG_1LF0RD_1LD0LE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE1LG_1RF0LD_1RD0RE_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LE_1RE1LA_1LC0RF_1RC0RG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RE_1LE1RA_1RC0LF_1LC0LG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_0LE0LA_0LF0RA_1RD1RC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_0RE0RA_0RF0LA_1LD1LC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_12 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE0LE_0LF1LD_0RA1LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_0RE0RE_0RF1RD_0LA1RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RD_0LE0LF_1RF1RC_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LD_0RE0RF_1LF1LC_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RE_1LE1RA_1RD0LF_0RG0LE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LE_1RE1LA_1LD0RF_0LG0RE_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1376_15 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RB_1LE1LC_0LF0LC_0LG1LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LB_1RE1RC_0RF0RC_0RG1RD_1RA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_16 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RF1RG_1RB0RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LF1LG_1LB0LA_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_17 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0LD_1RE0LC_1RF0RG_1LB0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1LD0RD_1LE0RC_1LF0LG_1RB0LD_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_18 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_0LB1RG_1LC0LA_1LC0LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_0RB1LG_1RC0RA_1RC0RE_0LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_19 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RA_1LE0LE_0LF0LD_1RG0LB_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LA_1RE0RE_0RF0RD_1LG0RB_0RC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_20 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE1LB_0LF0LD_1LA0RC_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE1RB_0RF0RD_1RA0LC_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_21 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RA_0RE0LC_1RF1LE_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0LA_0LE0RC_1LF1RE_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_22 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RG_1LE1RB_1LF1LE_1RB0LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LG_1RE1LB_1RF1RE_1LB0RF_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_23 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LE_1LE1RG_1LC1LF_1RE1LE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RE_1RE1LG_1RC1RF_1LE1RE_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1376_24 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LD_1LE0LC_1RB0LD_1RF1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RD_1RE0RC_1LB0RD_1LF1LG_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
