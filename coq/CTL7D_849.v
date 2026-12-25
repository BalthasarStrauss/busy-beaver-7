(* CTL7D_849.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 849) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_00 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD0RA_1LF1LE_---0RF_1LG1LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD0LA_1RF1RE_---0LF_1RG1RC_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1RB_1LC1LE_0RA1LA_0LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1LB_1RC1RE_0LA1RA_0RE1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1RE1RD_1LA0RB_0LA1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LB_1LE1LD_1RA0LB_0RA1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0LA1LE_0LD0LF_1LA0RE_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0RA1RE_0RD0RF_1RA0LE_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LE_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LC_0RE0RA_1RD1RE_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1LA0LE_0RC1LB_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_1RA0RE_0LC1RB_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_06 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD---_1LE1RG_1RC1LF_1RA0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD---_1RE1LG_1LC1RF_1LA0RE_1RE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RG_0LE0LD_1RE0RB_0RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LG_0RE0RD_1LE0LB_0LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0LG_1RC1LE_1LD1LF_0LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0RG_1LC1RE_1RD1RF_0RE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RA_0RE---_1LE0LF_1RG0LG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0LD1LA_0LE---_1RE0RF_1LG0RG_1LC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_10 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_1RE0LA_1LF0RD_0RA0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD---_1LE0RA_1RF0LD_0LA0RG_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1LD_0LE1LF_1LA1LC_---1LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1RD_0RE1RF_1RA1RC_---1RE_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_12 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RF0RD_1RE---_0LE0RC_1LG1RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LF0LD_1LE---_0RE0LC_1RG1LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RB1RD_1RE---_1RF1RE_1LA0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LB1LD_1LE---_1LF1LE_1RA0LG_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_14 : ~halts (TM_from_str "1RB0LG_0LC1LC_0RD1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_0LD1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_15 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_0RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_0LB0RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_16 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RF1LD_0LE1LB_0RC0LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1LF1RD_0RE1RB_0LC0RF_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_17 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LC0LF_1RB0RF_1LG0LA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LE_1RC0RF_1LB0LF_1RG0RA_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_18 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_19 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RD_1LE0LG_---1LF_1RD0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LD_1RE0RG_---1RF_1LD0RD_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LD_1LE0RB_1RB0LF_1LC1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RD_1RE0LB_1LB0RF_1RC1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_21 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0RD_0LE1LD_1RF1RE_0RC1LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RG0LD_0RE1RD_1LF1LE_0LC1RA_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_22 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LD0LD_1LA0LB_0RA0RF_1RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RD0RD_1RA0RB_0LA0LF_1LE1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_23 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RE0LD_1LA0LA_1RB1RF_1RA---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LE0RD_1RA0RA_1LB1LF_1LA---_0RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_849_24 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF1LD_1RE---_1LB1LF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LF1RD_1LE---_1RB1RF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
