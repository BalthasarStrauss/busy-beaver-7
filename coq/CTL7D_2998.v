(* CTL7D_2998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RD1RD_0RE---_1LA0LG_1LE1RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_0LD1LD_0LE---_1RA0RG_1RE1LA_0LC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA1LD_1RF1LG_1LD1RA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA1RD_1LF1RG_1RD1LA_0RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD1RF_1LB1LE_0RE1LD_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD1LF_1RB1RE_0LE1RD_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LA_1LC1LE_1LA0LF_1LG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1RA_1RC1RE_1RA0RF_1RG---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LD_1RE0RA_1LG1RF_1RD---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RD_1LE0LA_1RG1LF_1LD---_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA1LF_1RF0LG_1LD0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LE_0RA1RF_1LF0RG_1RD0LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_0LA---_1RA0LA_0RG0LB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_0RA---_1LA0RA_0LG0RB_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1LA0LF_1LF---_0RD0LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LG_1RA0RF_1RF---_0LD0RG_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD---_1LE1LA_1LA1LD_1RA0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD---_1RE1RA_1RA1RD_1LA0LG_1LD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_1LE---_0LF1LD_1LA1LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_1RE---_0RF1RD_1RA1RB_0LA1LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LE0LG_0LG0LF_1RD0RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RE0RG_0RG0RF_1LD0LE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD1RG_1LA1LF_1LF1RC_0LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_0LD1LG_1RA1RF_1RF1LC_0RA0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0LC_1LA0LC_1RB0LF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0RC_1RA0RC_1LB0RF_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RB_1LA1RF_1LD1LE_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0LB_1RA1LF_1RD1RE_0LG1LB_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_1RE0RA_0RA1LF_1LE0LG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD---_1LE0LA_0LA1RF_1RE0RG_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_15 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LE0RB_0LF1LD_1RG0RD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD---_1RE0LB_0RF1RD_1LG0LD_0RG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_16 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD0RD_0LA0RF_1LA0LB_0RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD0LD_0RA0LF_1RA0RB_0LG0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_17 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RE_0LA1LD_1RF1LG_1LD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD1LE_0RA1RD_1LF1RG_1RD0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RD1LE_1LA0LA_1LF0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_0LD1RE_1RA0RA_1RF0LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_19 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LB_1LE0RB_0LF1LD_0LA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RB_1RE0LB_0RF1RD_0RA0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_20 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RA_1LA1RA_1LC0LF_1RA1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LA_1RA1LA_1RC0RF_1LA1RC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_21 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_22 : ~halts (TM_from_str "1RB0LE_1LC---_1LD0RC_0LE0RE_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD0LC_0RE0LE_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_23 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LE0LD_0RB0LF_1RA1LG_0RA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0RE0RD_0LB0RF_1LA1RG_0LA1RF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2998_24 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_1RE0LF_1RB1LG_0LB0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RD1RA_1LE0RF_1LB1RG_0RB0RD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
