(* CTL7D_4876.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4876) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LA0RA_0LG0LF_1LE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RA0LA_0RG0RF_1RE0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC0RA_0RG1RF_---0LD_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC0LA_0LG1LF_---0RD_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1RA1LC_0RG0RF_---1RB_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1LA1RC_0LG0LF_---1LB_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_0RF1RA_1RG0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_0LF1LA_1LG0LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_0RG0LE_1RA0LD_0RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_0LG0RE_1LA0RD_0LA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RA0LD_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LA0RD_0LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RD_0LF1LE_0RE0LA_---0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LD_0RF1RE_0LE0RA_---0RC_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_09 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LA0RG_1RF1LA_0LB0RB_---1RB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_0RA0LG_1LF1RA_0RB0LB_---1LB_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1RE0LD_1LF1LC_0RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1LE0RD_1RF1RC_0LB1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD1RF_1LE0LF_1LA0LD_0LG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD1LF_1RE0RF_1RA0RD_0RG0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_12 : ~halts (TM_from_str "1RB1LE_0LB1RC_0RD0RF_1RE1RD_1LA0LA_1LA0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_0LD0LF_1LE1LD_1RA0RA_1RA0LG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_0RG0LD_---0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_0LG0RD_---0LA_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RF0LD_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_1LF0RD_---1LG_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_15 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RG0LD_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_1LG0RD_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_16 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LG_1RF0LD_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RG_1LF0RD_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_17 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_1LA1RB_0LF0LA_1RF0RG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_1RA1LB_0RF0RA_1LF0LG_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_18 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_1LA1RB_1LF0LA_1RD0RB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_1RA1LB_1RF0RA_1LD0LB_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4876_19 : ~halts (TM_from_str "1RB1LE_0LC1RC_0RE1RD_1LA1RG_1LF0RD_1LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_0LE1LD_1RA1LG_1RF0LD_1RA0RF_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_20 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LB_0RB0RG_0LF---_1LD0LB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA1RB_0LB0LG_0RF---_1RD0RB_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_21 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LB_0RB0RG_0LF---_1RD0LB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA1RB_0LB0LG_0RF---_1LD0RB_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE0LB_1RE1LF_0LD0LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RE0RB_1LE1RF_0RD0RA_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RA_0LA0RG_0LA1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LA_0RA0LG_0RA1LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4876_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_1RC0LG_1RB1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_1LC0RG_1LB1LG_1LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
