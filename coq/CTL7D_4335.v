(* CTL7D_4335.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4335) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_00 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD1RA_0LE1LE_1RF0LD_1RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD1LA_0RE1RE_1LF0RD_1LG0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_01 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---0LE_1RF1RE_0LF0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---0RE_1LF1LE_0RF0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_02 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_0RF0LE_0LG0LD_0LG---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_0LF0RE_0RG0RD_0RG---_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_03 : ~halts (TM_from_str "1RB1RD_0LC1LD_---0RD_1LE0RA_1LF1LG_1RD0RB_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RD_---0LD_1RE0LA_1RF1RG_1LD0LB_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_04 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_05 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_06 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_07 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LE_1RF0RE_1LC0LC_0RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RE_1LF0LE_1RC0RC_0LG1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RD1LC_1RG0LE_1RF1LE_0LC0RD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD1RC_1LG0RE_1LF1RE_0RC0LD_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_09 : ~halts (TM_from_str "1RB1RD_1LC0LA_---1LD_0RE1LA_1RG0LF_1LE0LB_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_---1RD_0LE1RA_1LG0RF_1RE0RB_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4335_10 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA---_1LF0RD_1LG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA---_1RF0LD_1RG0RF_1LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4335_11 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA1RC_1LF0RC_---0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LC_1RF0LC_---0RG_1RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4335_12 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA1RC_1LF0RC_---0LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LC_1RF0LC_---0RG_1RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_---1LA_1RA0LE_1LF1LE_1RB1LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---1RA_1LA0RE_1RF1RE_1LB1RG_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1LE0LB_0LC1LE_1RG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LF0RD_1RE0RB_0RC1RE_1LG---_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RG0RA_1LE1RD_1RC1LF_0LA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LG0LA_1RE1LD_1LC1RF_0RA0RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_16 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LC0RF_1RB1LB_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA0RB_0RC0LF_1LB1RB_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_17 : ~halts (TM_from_str "1RB1RD_1RC---_1LC0RD_1RA1RE_0RF0LF_1LG0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RC0LD_1LA1LE_0LF0RF_1RG0RG_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4335_18 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0LE_0RG0LC_1LF0RA_1LA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0RE_0LG0RC_1RF0LA_1RA0RF_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_19 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD1RA_0LE0LG_1RE1LF_1LD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD1LA_0RE0RG_1LE1RF_1RD1LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_20 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RD_0RA1LE_1RF0LF_0LD1LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LD_0LA1RE_1LF0RF_0RD1RG_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4335_21 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0RE1RG_1LF0RE_0LF0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0LE1LG_1RF0LE_0RF0RA_---1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_22 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RF_1LA1LD_0LD1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LF_1RA1RD_0RD1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4335_23 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD---_0LA1RD_1LF0RE_0LF1LA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD---_0RA1LD_1RF0LE_0RF1RA_0LD1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4335_24 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0LD_0LB0RA_1RC1RF_1LB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0RD_0RB0LA_1LC1LF_1RB1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
