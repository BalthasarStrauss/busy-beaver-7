(* CTL7D_4957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RE_1RC0LA_1RF1LD_0RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LE_1LC0RA_1LF1RD_0LA1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_01 : ~halts (TM_from_str "1RB0LE_0LC0RA_0LG1LD_1LA1LE_1RA1LF_0LE1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_0RG1RD_1RA1RE_1LA1RF_0RE1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1LD_1LE0LG_1RF0LF_1RB1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1RD_1RE0RG_1LF0RF_1LB1RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4957_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1LD_1LE1LF_1LA0RF_0LA0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1RD_1RE1RF_1RA0LF_0RA0RG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LA0RD_1LB1RG_---1LF_0LA0RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RA0LD_1RB1LG_---1RF_0RA0LE_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_05 : ~halts (TM_from_str "1RB0LE_0LC0RC_1RA1RD_1LE1RD_0LG1LF_0LB1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1LA1LD_1RE1LD_0RG1RF_0RB1RA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE0RG_1LA0LD_1RD0RE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_---1RD_1RE0LG_1RA0RD_1LD0LE_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_07 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA1RE_1RF1LE_0RA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA1LE_1LF1RE_0LA0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_08 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD1LC_0RB1LE_0LF1LE_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD1RC_0LB1RE_0RF1RE_0RC0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LF_1LE1RE_1RD0LA_0RG0RB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RF_1RE1LE_1LD0RA_0LG0LB_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1LF_1LE1RE_1RD0LA_0RG0RB_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1RF_1RE1LE_1LD0RA_0LG0LB_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0LA_1LE1RC_---1LA_1RG1LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0RA_1RE1LC_---1RA_1LG1RG_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RG_0RE1LF_0LF1LC_1LA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LG_0LE1RF_0RF1RC_1RA1LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LA0RB_1LC1LF_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RD_1RA0LB_1RC1RF_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_1RE0RA_1LC0RB_0LG---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_1LE0LA_1RC0LB_0RG---_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_15 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_---1LA_1LA0LA_1RB0RG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RC1LD_---1RA_1RA0RA_1LB0LG_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_16 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1RB_1LA1RG_1RF0LA_1LE0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1LB_1RA1LG_1LF0RA_1RE0RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_17 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LC1RD_---1LA_1RF0LA_0LD0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RC1LD_---1RA_1LF0RA_0RD0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_18 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LC1RD_---1LA_1RF0LA_1LG0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RC1LD_---1RA_1LF0RA_1RG0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_19 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD---_1LA1RA_1RF0LF_0LD0LE_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD---_1RA1LA_1LF0RF_0RD0RE_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LE_1LE0RF_1LC0LD_1RA0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RE_1RE0LF_1RC0RD_1LA0LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_21 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0LF_1RE0RD_1LF1RG_1LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1LD0RF_1LE0LD_1RF1LG_1RC0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_22 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD1RC_1LD1RA_0LF1LE_1LB1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0LD1LC_1RD1LA_0RF1RE_1RB1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_23 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RB_1LE1LF_0RA1LD_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LB_1RE1RF_0LA1RD_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4957_24 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD---_1LE1RF_1RG1LA_1RD0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD---_1RE1LF_1LG1RA_1LD0RA_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
