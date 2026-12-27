(* CTL7D_3420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LB0LD_1RE---_0RB1LF_0LG1LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RB0RD_1LE---_0LB1RF_0RG1RF_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LB_1RE1LF_0RA1RE_1RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RB_1LE1RF_0LA1LE_1LE0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_1LB0LG_1RB1RA_0RC---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_1RB0RG_1LB1LA_0LC---_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RE1LF_---1RA_1LB0RG_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LE1RF_---1LA_1RB0LG_0LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_04 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---0RE_1LF1RE_1RD0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---0LE_1RF1LE_1LD0LG_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_---1LD_1LE0RA_1RD1RA_1LG1RE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_---1RD_1RE0LA_1LD1LA_1RG1LE_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RB1RE_---0RA_1RG1RA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LB1LE_---0LA_1LG1LA_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1RE0LG_0RG0LB_1RA0RE_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1LE0RG_0LG0RB_1LA0LE_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE1LD_0LC1LB_1RF1LC_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE1RD_0RC1RB_1LF1RC_1LG0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RD1LB_0LE0LD_1RE0RA_1LD0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LD1RB_0RE0RD_1LE0LA_1RD0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LE1LA_1LG1RC_1LA0LC_0RD0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RE1RA_1RG1LC_1RA0RC_0LD0LA_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE1LD_1RA1RG_0RE1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE1RD_1LA1LG_0LE1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RD1LB_1RA0RA_1RG1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1LD1RB_1LA0LA_1LG1LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3420_13 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RG0LD_1LE0RG_1RA0RC_0RE---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LG0RD_1RE0LG_1LA0LC_0LE---_0RG0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_1RF0LC_0LC0RF_1RG0RD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_1LF0RC_0RC0LF_1LG0LD_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_15 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RD_1LE0LC_1RA1LD_1LF0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LD_1RE0RC_1LA1RD_1RF0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_16 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RD_1LE1LB_0RA0RG_0RE1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LD_1RE1RB_0LA0LG_0LE1LC_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_17 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0RF_1LE---_0LF0LB_1LB1RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD0LF_1RE---_0RF0RB_1RB1LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_18 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LE_0LD0RC_1LD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RE_0RD0LC_1RD1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_19 : ~halts (TM_from_str "1RB1RF_1RC0LF_0LD0LG_1RE1LE_1RA0LD_0RC0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_0RD0RG_1LE1RE_1LA0RD_0LC0LD_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_20 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1RA_0RA0LE_1RF1LE_0LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1LA_0LA0RE_1LF1RE_0RD0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_21 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1LE_1LC0RA_1RF0LC_---0RB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD1RE_1RC0LA_1LF0RC_---0LB_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_22 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LG_0RA0LE_0LA1LC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RG_0LA0RE_0RA1RC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_23 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1LD_1LE1LC_0RA0LD_1RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1LD1RD_1RE1RC_0LA0RD_1LG1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3420_24 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LE_1LE1RD_0RF1LC_1RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RE_1RE1LD_0LF1RC_1LB0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
