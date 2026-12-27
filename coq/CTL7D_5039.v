(* CTL7D_5039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5039_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_01 : ~halts (TM_from_str "1RB1LB_1LC1LA_0LD0LB_1LE---_1RF1RG_1LA0RE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0RD0RB_1RE---_1LF1LG_1RA0LE_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5039_02 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LE1LD_1LA---_0RF0LC_1RB0RG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RE1RD_1RA---_0LF0RC_1LB0LG_1LF1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_03 : ~halts (TM_from_str "1RB1LB_1LC1LF_0LE0RD_---1LC_1LA0LD_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_0RE0LD_---1RC_1RA0RD_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5039_04 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LD0RD_1RE1LD_---1RF_1LA0RC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1RD0LD_1LE1RD_---1LF_1RA0LC_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_05 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RA0LD_1LE1RG_0LB0RD_0RE0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LA0RD_1RE1LG_0RB0LD_0LE0LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0LB_0RF1RE_1LA1RD_1LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0RB_0LF1LE_1RA1LD_1RC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_07 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RA1RE_0LG0RF_---0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LA1LE_0RG0LF_---0LG_1RE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_08 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RG_---0RE_0LF0RF_1LF0LA_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LG_---0LE_0RF0LF_1RF0RA_1RE0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_09 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD1LG_1LE0RC_0LA---_0LB1LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD1RG_1RE0LC_0RA---_0RB1RD_0RB1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_10 : ~halts (TM_from_str "1RB1LB_1RC0RG_0LD0RE_1LA0LE_1LD1LF_0LC---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_0RD0LE_1RA0RE_1RD1RF_0RC---_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_11 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_1RG0LE_0RF1LE_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_1LG0RE_0LF1RE_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_12 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RG_0LE0LA_1RF1LD_0RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA1LG_0RE0RA_1LF1RD_0LG---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_13 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RC_0LF0RE_0LG0RF_1LF0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LC_0RF0LE_0RG0LF_1RF0RA_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_14 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RC_0LF0RE_---0RF_1LF0LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_1RD0LC_0RF0LE_---0LF_1RF0RA_1LB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_15 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LA1RG_1RF0LE_1RD1LD_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RA1LG_1LF0RE_1LD1RD_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_16 : ~halts (TM_from_str "1RB1LC_0LA0LF_0LD1LG_0RE0LD_1LA1RE_---1RD_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_0RD1RG_0LE0RD_1RA1LE_---1LD_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_---1RE_1LA1RF_0RA1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_---1LE_1RA1LF_0LA1LG_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_18 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_0LG1RE_1LA1RF_0RA1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_0RG1LE_1RA1LF_0LA1LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_19 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_0RD1RE_1LA1RF_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_0LD1LE_1RA1LF_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_20 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB1RE_1RF0LF_0RG0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LE_1RB1LE_1LF0RF_0LG0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_21 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LB1RE_1RF0LF_1LA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1RB1LE_1LF0RF_1RA0LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5039_22 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1LA_1RE0RA_0RF0LC_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD1RA_1LE0LA_0LF0RC_---1LG_0LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_23 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RC0LD_1LB1RE_1RF0RG_0RD0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LC0RD_1RB1LE_1LF0LG_0LD0LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5039_24 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD1LF_0RE1RD_0RF1LF_1LB1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD1RF_0LE1LD_0LF1RF_1RB1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
