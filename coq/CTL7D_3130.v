(* CTL7D_3130.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3130) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_00 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1RE1LA_0LA0LD_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1LE1RA_0RA0RD_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_01 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD1RD_1LA0RB_0LA0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD1LD_1RA0LB_0RA0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RF_1LE0RE_1LA0LA_1RG0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LF_1RE0LE_1RA0RA_1LG0RE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_03 : ~halts (TM_from_str "1RB1LF_0LC---_1RE1RD_0RC1LF_1LD0RF_0LA0RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LE1LD_0LC1RF_1RD0LF_0RA0LG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_04 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_05 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RE0LD_0RE1LG_1LA0RD_1RC---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_1LE0RD_0LE1RG_1RA0LD_1LC---_1LE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_06 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RC_1RE0LE_1LE0LF_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LC_1LE0RE_1RE0RF_1LG1RF_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1LG_1RE0RA_0LA0LE_1RF1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1RG_1LE0LA_0RA0RE_1LF1RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_08 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RG_0RE0LA_1LA1LE_0LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LG_0LE0RA_1RA1RE_0RE0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_09 : ~halts (TM_from_str "1RB1LF_1LC---_0LD1LC_1RE0LA_0RF1RG_0LG0RC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0RD1RC_1LE0RA_0LF1LG_0RG0LC_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_0LB0RE_1LC1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_0RB0LE_1RC1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RG1LD_1RE0LA_0RF1LA_1RB0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LG1RD_1LE0RA_0LF1RA_1LB0RD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LA0RE_1RB1LA_1LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RA0LE_1LB1RA_1RG---_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LE0RE_1RB1LE_1LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RE0LE_1LB1RE_1RG---_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE1RF_1LA1RE_0LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE1LF_1RA1LE_0RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_0RD1LA_1RC1RG_1RF1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_0LD1RA_1LC1LG_1LF1RC_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_16 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LA_1LG0RE_1LC1RE_---0LC_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD1RA_1RG0LE_1RC1LE_---0RC_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_17 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_1LC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_1RC1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_18 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD1LC_1RA0LE_1LC0LF_1LG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD1RC_1LA0RE_1RC0RF_1RG0LB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_19 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0RB_1RE0LD_1RC0RG_1RG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0LB_1LE0RD_1LC0LG_1LG0RC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_20 : ~halts (TM_from_str "1RB1LF_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1RC0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1LC0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_21 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_22 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_0LE0RA_0LA1LE_0LE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LB_0RE0LA_0RA1RE_0RE1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_23 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD1RA_---1LE_1RF0RA_0LG0RB_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD1LA_---1RE_1LF0LA_0RG0LB_0RB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3130_24 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_0LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_0RG0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
