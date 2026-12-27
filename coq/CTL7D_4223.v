(* CTL7D_4223.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4223) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_00 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RA0LD_0LE1RB_1RC1LF_1RD0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1LA0RD_0RE1LB_1LC1RF_1LD0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_01 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LD1LC_1LE0RB_1RA0LA_---0LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RD1RC_1RE0LB_1LA0RA_---0RE_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD0LC_1RE---_0RF1RA_0LB1RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LD0RC_1LE---_0LF1LA_0RB1LG_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA1LD_1RE1LE_0LC1RA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA1RD_1LE1RE_0RC1LA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE0LD_1LA1RE_1LC1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE0RD_1RA1LE_1RC1RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD1LC_1LA1LD_1RA0RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD1RC_1RA1RD_1LA0LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_06 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_07 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LE0LD_0RA0LG_1LF1LE_1RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RE0RD_0LA0RG_1RF1RE_1LG0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_08 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RE0LD_1LE0LB_0RA0RG_0LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1LE0RD_1RE0RB_0LA0LG_0RG---_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RG1RE_0RC0RB_---0LE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1RA_0LG1LE_0LC0LB_---0RE_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LF0RE_1LB1LC_0LE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RF0LE_1RB1RC_0RE0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4223_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE0LD_1RA0LA_0RC1LG_1LC0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RE0RD_1LA0RA_0LC1RG_1RC0RA_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_12 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE1RD_1LG1RC_1LF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RE1LD_1RG1LC_1RF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LD0RC_0LA0RC_1LG1LA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RD0LC_0RA0LC_1RG1RA_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_14 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RA_1RE0RG_1LB1RA_1RE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LA_1LE0LG_1RB1LA_1LE0RA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_15 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RC_1LG1LE_1RC1LA_---0LD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LC_1RG1RE_1LC1RA_---0RD_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_16 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD0LF_1RE0RC_1LC1RG_1LC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD0RF_1LE0LC_1RC1LG_1RC0RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_17 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RD_0RE1RD_1LF0LA_1LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0LD_0LE1LD_1RF0RA_1RA0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_18 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_1RA0LE_0RG0LD_0LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_1LA0RE_0LG0RD_0RF0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_19 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD1LG_1RE0LA_1LF0LD_---0LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD1RG_1LE0RA_1RF0RD_---0RG_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_20 : ~halts (TM_from_str "1RB1LG_0LC---_0RE1LD_1LC0LG_1LA0RF_1RE1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_0LE1RD_1RC0RG_1RA0LF_1LE1RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_21 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LB1RD_1RE---_0RF0RC_1LA0LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0RB1LD_1LE---_0LF0LC_1RA0RC_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_22 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1LE1RF_1LC1LE_1LD1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LE_1RE1LF_1RC1RE_1RD1LA_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_23 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LE_1LE0RF_1LC0RD_1RE1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RE_1RE0LF_1RC0LD_1LE1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4223_24 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LA_0LE0LA_1LA1RC_1LE---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RA_0RE0RA_1RA1LC_1RE---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
