(* CTL7D_1690.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1690) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0LD_0RF1RA_1RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0RD_0LF1LA_1LG---_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_0LE1RA_1LA1LE_0RB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LG1RD_0RE1LA_1RA1RE_0LB0RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RA1LD_1RE0LA_1LB1RF_0RC0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LA1RD_1LE0RA_1RB1LF_0LC0LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_03 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_04 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_0LE0RF_0RE1LA_0LG---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RA0RD_0RE0LF_0LE1RA_0RG---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_05 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_0LE1LF_0RE1LA_1LF1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RA0RD_0RE1RF_0LE1RA_1RF1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD1LC_0RE1LA_1LE1RF_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1LD1RC_0LE1RA_1RE1LF_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LC0RG_1RF0RA_0RC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_0RC0LG_1LF0LA_0LC0LE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LA_1RE0LA_0RF1RD_0LB0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RA_1LE0RA_0LF1LD_0RB0LC_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RA_1RF0LE_1LD0LD_1RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LA_1LF0RE_1RD0RD_1LB0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1LC_1RE1LD_1RF1RA_0RB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RD1RC_1LE1RD_1LF1LA_0LB0LG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1RG1LE_0LD1LA_0RC0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_1LG1RE_0RD1RA_0LC0LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LF_0LE---_0RB1LF_1LA0LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1LD1RF_0RE---_0LB1RF_1RA0RG_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_13 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_1RE0LA_1RB1RC_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_1LE0RA_1LB1LC_1LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_14 : ~halts (TM_from_str "1RB0LD_0LB1LC_0RD0LA_1LG0RE_1RF1LA_0RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_0LD0RA_1RG0LE_1LF1RA_0LD0LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_15 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1LB0RB_1RF1RG_---1LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA0LD_1RB0LB_1LF1LG_---1RE_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_16 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RD_1LE0LB_---1LF_1LA1LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_1LD1LD_1RE0RB_---1RF_1RA1RF_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_17 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RD_1LE0LB_---1RF_1LA1LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_1LD1LD_1RE0RB_---1LF_1RA1RF_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_18 : ~halts (TM_from_str "1RB0LD_0LC1LE_---1RD_0RE0LB_1LF0RG_1LA0LA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RE_---1LD_0LE0RB_1RF0LG_1RA0RA_1LF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_19 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RD1LB_1RE1LG_1LC0RF_1RD1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RF_0LD1RB_1LE1RG_1RC0LF_1LD1LE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_20 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA0RF_0RB0RF_0LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD0LC_1RA0LF_0LB0LF_0RB0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_21 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RF_1LB1LE_1LD0RD_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LF_1RB1RE_1RD0LD_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_22 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD---_1LA0LA_1RF1RE_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD---_1RA0RA_1LF1LE_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_23 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RF_1LB0LG_0LA0LE_1RA---_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LF_1RB0RG_0RA0RE_1LA---_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1690_24 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RF_1LE1LD_0RC0LB_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LF_1RE1RD_0LC0RB_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
