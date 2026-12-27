(* CTL7D_3016.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3016) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_00 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LD0LC_0LE0RG_1RE1RF_1LD---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0RD0RC_0RE0LG_1LE1LF_1RD---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0RA_0LE0LG_1LA0LB_1LB0RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---0LA_0RE0RG_1RA0RB_1RB0LA_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1RG_1RE0LA_1RF1LE_0RA1RD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD1LG_1LE0RA_1LF1RE_0LA1LD_0LC1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_03 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LC_0RE0RF_1LF1RD_0LG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RC_0LE0LF_1RF1LD_0RG0LA_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_04 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0LC_1RE1LA_0LA0RF_1RB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0RC_1LE1RA_0RA0LF_1LB0LG_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_05 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA1RF_1LG1LE_0LA1LA_1RA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA1LF_1RG1RE_0RA1RA_1LA0LC_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_06 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB1LA_0LE1LC_1RF0RG_1RE---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RB1RA_0RE1RC_1LF0LG_1LE---_0LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RB_1LB0RA_1LB0LF_1LG1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LB_1RB0LA_1RB0RF_1RG1RE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA1RG_---0LE_0LF0LB_1RG1LB_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0RA1LG_---0RE_0RF0RB_1LG1RB_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LC_1RB0LE_1LC0LF_0LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RC_1LB0RE_1RC0RF_0RB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LE_1RF0RC_1LC0LA_---1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RE_1LF0LC_1RC0RA_---1LG_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1RA1LC_0LG1RF_---0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1LA1RC_0RG1LF_---0RG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RF_0LA1LE_0RC1LA_0RG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LF_0RA1RE_0LC1RA_0LG1RD_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LB_0LF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RB_0RF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3016_15 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LD1RF_1LE0LA_1LA1RE_1RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RD1LF_1RE0RA_1RA1LE_1LE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_16 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0LD_1LE0LC_1RF0LE_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0RD_1RE0RC_1LF0RE_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_17 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_1LF1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_1RF1LF_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_18 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA1LA_1RF0LE_1RC0LB_0LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA1RA_1LF0RE_1LC0RB_0RC1LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_19 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD1RF_1LA0LE_1LD0RA_1RG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD1LF_1RA0RE_1RD0LA_1LG0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3016_20 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RG_0LE0LD_0RF1LA_1RB0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LG_0RE0RD_0LF1RA_1LB0LD_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_21 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD---_1RE0LG_0LB1RF_1LA0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD---_1LE0RG_0RB1LF_1RA0LA_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LF_---1RE_1RA0LC_1RG1LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RF_---1LE_1LA0RC_1LG1RC_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_23 : ~halts (TM_from_str "1RB1LE_0LC0RC_---1RD_1LA1RF_1LA0LA_0RA1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_---1LD_1RA1LF_1RA0RA_0LA1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3016_24 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0LD_1RA1LD_1LC0LF_1LA0RD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0RD_1LA1RD_1RC0RF_1RA0LD_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
