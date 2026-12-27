(* CTL7D_3513.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3513) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_---0LB_0RF0LF_0RD1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_---0RB_0LF0RF_0LD1LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RE_0LB0LF_1LA0RB_0LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LE_0RB0RF_1RA0LB_0RG---_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0LF_---0LF_1LB1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0RF_---0RF_1RB1LG_1LB0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3513_03 : ~halts (TM_from_str "1RB1LC_1LA1RG_0RD1LE_---0RC_0LF0LF_1RA1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0LD1RE_---0LC_0RF0RF_1LA1RF_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1LF1RA_1RF0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1RF1LA_1LF0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_05 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LA0RB_0LB1RE_0RG1RF_1LA0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RA0LB_0RB1LE_0LG1LF_1RA0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD1LC_0RE0LG_1RB0RF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RD1RC_0LE0RG_1LB0LF_1LA0RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_07 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LE_1LA0RB_1RF0RE_0LA0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RE_1RA0LB_1LF0LE_0RA0LG_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_08 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LG_1RE0RF_1RF0LE_1LA1RF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1RG_1LE0LF_1LF0RE_1RA1LF_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LA1LG_0RF0RB_0LF1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RA1RG_0LF0LB_0RF1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_1RE1LA_0LD---_0RG1RB_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_1LE1RA_0RD---_0LG1LB_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_11 : ~halts (TM_from_str "1RB1LD_0LC---_1LA0RD_1LE1RG_0LF0LE_1RF1LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RA0LD_1RE1LG_0RF0RE_1LF1RA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_12 : ~halts (TM_from_str "1RB1LD_0LC0RE_---0LD_1RE1LF_1RF1RG_1LA0LC_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_---0RD_1LE1RF_1LF1LG_1RA0RC_0LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_13 : ~halts (TM_from_str "1RB1LD_0LC1LA_---1LA_1LE0LB_0LF0LE_1RF0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RA_---1RA_1RE0RB_0RF0RE_1LF0LG_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD---_0RE0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_15 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0LE_0LA0RB_1LE1LF_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0RE_0RA0LB_1RE1RF_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_16 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD0RF_1LE0LG_1LF1RF_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD0LF_1RE0RG_1RF1LF_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_17 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1RE1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1LE1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_18 : ~halts (TM_from_str "1RB1LD_1LC---_1RG0LD_0RE0LC_1LF1RG_0LC0LA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LG0RD_0LE0RC_1RF1LG_0RC0RA_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_19 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RA0LD_0RE0LE_1RF1LG_0RB1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LA0RD_0LE0RE_1LF1RG_0LB1LB_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_20 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RA0LB_1RF1LE_0RA0RG_---1RE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LA0RB_1LF1RE_0LA0LG_---1LE_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_21 : ~halts (TM_from_str "1RB1LD_1LC1LD_---0RA_0LE1LD_1RF0LF_0RG1LC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_---0LA_0RE1RD_1LF0RF_0LG1RC_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0RD1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0LD1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_23 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RB0LD_1RA0LA_1RF0RF_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LB0RD_1LA0RA_1LF0LF_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3513_24 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0LB_1LG1RE_1RF0RC_0RA1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD0RB_1RG1LE_1LF0LC_0LA1LA_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
