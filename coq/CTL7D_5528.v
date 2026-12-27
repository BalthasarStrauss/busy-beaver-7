(* CTL7D_5528.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5528) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_1RF1LD_0LA---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_1LF1RD_0RA---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0RD_1LF1LB_---0RF_0RA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LE0LD_1RF1RB_---0LF_0LA0RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LG0LD_0RD1LE_1RB0LA_1RE1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RG0RD_0LD1RE_1LB0RA_1LE1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1LC1LF_0RD---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1RC1RF_0LD---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1RD1LE_1LF0LC_1LB---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1LD1RE_1RF0RC_1RB---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RB_1RG0LE_1RF1LF_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LB_1LG0RE_1LF1RF_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_06 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_---0LC_1LF1RE_0RB1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_---0RC_1RF1LE_0LB1RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RB1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_08 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RF_0LA0RG_1LD1LB_0LD---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LF_0RA0LG_1RD1RB_0RD---_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD0RA_1RA0RE_---0LF_0LG1RC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RD0LA_1LA0LE_---0RF_0RG1LC_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG0LD_0LE0LC_0RF1LD_0RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG0RD_0RE0RC_0LF1RD_0LB0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_0RF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_0LB1RE_1LC0RF_0LF1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LD_1LA1LC_0RG1RF_1LF1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD0RD_1RA1RC_0LG1LF_1RF1RD_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_13 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RF1RD_1RE1RG_1LA0RA_1LF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_1LF1LD_1LE1LG_1RA0LA_1RF0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_14 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LB1LD_0LE1LG_1LA0LB_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RB1RD_0RE1RG_1RA0RB_0LB0LF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_15 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE1LA_1RG0LF_1LC---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE1RA_1LG0RF_1RC---_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_16 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RG_0RE1RD_1LF0RB_1LA0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LG_0LE1LD_1RF0LB_1RA0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_17 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD---_0LD1RA_1LE0RF_1LA0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD---_0RD1LA_1RE0LF_1RA0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_18 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LG_---0RF_1RB0RB_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_0RE0RG_---0LF_1LB0LB_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_19 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RF_0RE1LE_---0LF_1RG0LA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD1LF_0LE1RE_---0RF_1LG0RA_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_20 : ~halts (TM_from_str "1RB1LB_1RC0RB_0LD1RB_1LF1LE_0LD1RF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0RD1LB_1RF1RE_0RD1LF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_21 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_0LB0LE_1LF0LD_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_0RB0RE_1RF0RD_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_22 : ~halts (TM_from_str "1RB1LB_1RC1RG_0LD1RE_1RC1LD_1RA0LF_0RE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0RD1LE_1LC1RD_1LA0RF_0LE1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_23 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD0RF_0RE0LD_1RA1RF_---1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1RD0LF_0LE0RD_1LA1LF_---1LG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5528_24 : ~halts (TM_from_str "1RB1LC_0RC1RE_0RD0LF_1RE---_1LF1RA_1RA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_0LD0RF_1LE---_1RF1LA_1LA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
