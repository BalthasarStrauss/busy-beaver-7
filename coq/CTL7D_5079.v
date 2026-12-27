(* CTL7D_5079.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5079) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_---0LD_1RD0LE_1LA1LF_1LC1RF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_---0RD_1LD0RE_1RA1RF_1RC1LF_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LB_1RA0LE_1RB1LF_1RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD0RB_1LA0RE_1LB1RF_1LG---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LD0LC_1RD1RE_1LA1RF_1RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RD0RC_1LD1LE_1RA1LF_1LG0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_03 : ~halts (TM_from_str "1RB1LE_1LC1RC_1LA0RD_1RC1LA_0RF0LA_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1RA0LD_1LC1RA_0LF0RA_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5079_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RE1RF_1LC0RF_0LC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_0LE1LF_1RC0LF_0RC1LG_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LD_0RB1RB_0LC1LF_---0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RD_0LB1LB_0RC1RF_---0RG_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_07 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RC0LD_1LE1LD_1RF0LC_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LC0RD_1RE1RD_1LF0RC_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_08 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE1LD_0LB1LE_1LG0RC_0RE0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LE1RD_0RB1RE_1RG0LC_0LE0LD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_09 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1LD_1RA1LF_1RC0LB_1LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF1RD_1LA1RF_1LC0RB_1RA0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1LE0LD_1RF0LG_1LA0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LG_1RE0RD_1LF0RG_1RA0LA_0RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_11 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1LA0RC_1LF1LC_1RE0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_1RA0LC_1RF1RC_1LE0RG_0RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_0RB1LE_0RF0LA_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LB_0LB1RE_0LF0RA_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_0LE0LC_1RG1LD_0RA---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0LF_0RE0RC_1LG1RD_0LA---_0RA0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD1LD_1RA1LC_---0LC_0LG1RF_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD1RD_1LA1RC_---0RC_0RG1LF_1RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_15 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD1RB_1LD0LE_1LA0LA_0RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD1LB_1RD0RE_1RA0RA_0LG0RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LG_---0LA_1LA0RC_1RG1RB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RG_---0RA_1RA0LC_1LG1LB_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_1LG1LA_0RD---_1RB0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_1RG1RA_0LD---_1LB0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LG_---1RA_1LA0LA_1LC1RB_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RG_---1LA_1RA0RA_1RC1LB_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_19 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1RB0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_20 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1RG0LA_0LF1RB_0RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1LG0RA_0RF1LB_0LC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_21 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1RG0LA_0LF1RB_1RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1LG0RA_0RF1LB_1LB1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_22 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RE_0LA0RF_0LB1LE_1RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LE_0RA0LF_0RB1RE_1LE1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_23 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RE_1RA1LD_1RD1LB_---0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD0LE_1LA1RD_1LD1RB_---0RG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5079_24 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RE_1LA0RG_0LA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LE_1RA0LG_0RA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
