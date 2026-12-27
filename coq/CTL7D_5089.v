(* CTL7D_5089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_0RD0RG_1LE---_1LF1RF_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0LD0LG_1RE---_1RF1LF_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE1LB_0LA1LF_1RA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE1RB_0RA1RF_1LA1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_02 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0RB_1RE---_1LF1RC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0LB_1LE---_1RF1LC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_03 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD1LC_1LA1LE_1LC1LD_0RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_0RD1RC_1RA1RE_1RC1RD_0LG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE1LB_0LF0LE_1LA1LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE1RB_0RF0RE_1RA1RF_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE1LB_0LF0LE_1LA1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE1RB_0RF0RE_1RA1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_06 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0LF_0RE1LD_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1LD0RF_0LE1RD_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_07 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LA1RC_---1LE_1RA0LF_1LG1LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RD_1RA1LC_---1RE_1LA0RF_1RG1RE_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_08 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LA1RC_---1LE_1RA0LF_1LG1LE_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RD_1RA1LC_---1RE_1LA0RF_1RG1RE_0LA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_09 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LC1RD_---1LE_1RB0LF_1LE0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1RC1LD_---1RE_1LB0RF_1RE0RE_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_10 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LC1RD_---1LE_1RB0LF_1LE0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1RC1LD_---1RE_1LB0RF_1RE0RE_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_11 : ~halts (TM_from_str "1RB1RB_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_12 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RA1LD_1RE1LF_1RG1RA_0LD1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1LA1RD_1LE1RF_1LG1LA_0RD1RC_---0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5089_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0LG_1LG1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1LE0RG_1RG1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_14 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_1RB0LE_1LG1RF_1LF0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_1LB0RE_1RG1LF_1RF0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_15 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_1RB1LE_0RF0LD_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_1LB1RE_0LF0RD_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_16 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_0RF1LC_1LA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_0LF1RC_1RA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_17 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD---_1LE1LD_0LF0LE_1RF1LA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD---_1RE1RD_0RF0RE_1LF1RA_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5089_18 : ~halts (TM_from_str "1RB1RC_0LA1RA_0LD---_1RE0RD_1LF0LB_1LG0LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LA_0RD---_1LE0LD_1RF0RB_1RG0RF_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_19 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD0RC_0LD1LA_0RG0RF_0LB---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD0LC_0RD1RA_0LG0LF_0RB---_0RA1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_20 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RE0LE_0LF1LF_1LD1RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LE0RE_0RF1RF_1RD1LG_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_21 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LF_0LF0RA_0LG1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RF_0RF0LA_0RG1RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LF_0LF0RA_0LG1LG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RF_0RF0LA_0RG1RG_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LF_0LF0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RF_0RF0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5089_24 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1RD_1LE1RG_1RA0LF_0LD0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LE1LD_1RE1LG_1LA0RF_0RD0LA_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
