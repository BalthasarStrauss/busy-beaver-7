(* CTL7D_2484.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2484) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_00 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_01 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0RD_1LB1LD_---1RF_1LB0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0LD_1RB1RD_---1LF_1RB0LG_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RG1RD_0LE1RE_1LB1RC_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LG1LD_0RE1LE_1RB1LC_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1RC_1LA1LE_1LG1LF_1LC0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1LC_1RA1RE_1RG1RF_1RC0RD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2484_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA1LD_1LB0LD_0LB1RF_1RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA1RD_1RB0RD_0RB1LF_1LG0RA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_05 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1RA0RD_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1LA0LD_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LC_1RD0RE_0LF1RG_0LG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RC_1LD0LE_0RF1LG_0RG---_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_07 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD0LB_0RA1RD_0LF0RC_1LC1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD0RB_0LA1LD_0RF0LC_1RC1RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LA1LE_0LG0LF_1RB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RA1RE_0RG0RF_1LB0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_09 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RE1LD_0LB1LF_1LC0RA_1LG0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LE1RD_0RB1RF_1RC0LA_1RG0RC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_10 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_0LB0LC_0RF1RG_---1RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_0RB0RC_0LF1LG_---1LE_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LE0LG_1RB0LC_0RA---_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RE0RG_1LB0RC_0LA---_0RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LG_---0LE_1RA1LF_1LA0LF_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RG_---0RE_1LA1RF_1RA0RF_0RG0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_13 : ~halts (TM_from_str "1RB1RE_1RC1LC_0LD1LB_1RE1LC_0RA0RF_1RG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RC_0RD1RB_1LE1RC_0LA0LF_1LG0LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_14 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0LC_0RA1LB_1RF0RG_1RE0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_1RD0RC_0LA1RB_1LF0LG_1LE0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_15 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LA_1LE0RC_1LG0RA_0LD1RE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RA_1RE0LC_1RG0LA_0RD1LE_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_16 : ~halts (TM_from_str "1RB1RF_0RC0LB_1RD1RA_0LE0LF_1RF1LE_1RC1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1LD1LA_0RE0RF_1LF1RE_1LC1RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_17 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0LA_1LE0LC_0LA1LC_0RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD0RA_1RE0RC_0RA1RC_0LA0LG_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_18 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LF_1LE0LF_1RB0LD_1LG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RF_1RE0RF_1LB0RD_1RG1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_19 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_20 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RC_1LB0LA_1LG0LD_1LF1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1LC_1RB0RA_1RG0RD_1RF1RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_21 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2484_22 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0LE_1RC0LG_---1LA_0RA1RD_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD0RE_1LC0RG_---1RA_0LA1LD_1RF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_23 : ~halts (TM_from_str "1RB1RF_0RC1RE_1RD0LG_1LD0LE_0LA1RA_1LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1LD0RG_1RD0RE_0RA1LA_1RG---_0LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2484_24 : ~halts (TM_from_str "1RB1RF_1LB0RC_0RE0LD_1LC0LG_1LF1RA_1LD---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_0LE0RD_1RC0RG_1RF1LA_1RD---_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
