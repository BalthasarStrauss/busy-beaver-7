(* CTL7D_5413.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5413) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_00 : ~halts (TM_from_str "1RB0RG_1RC1RC_1LD0RF_0RG1LE_1LD0LF_1LD0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1RD0LF_0LG1RE_1RD0RF_1RD0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_01 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE---_0LC1RF_0RD0RC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE---_0RC1LF_0LD0LC_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_02 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA1RD_1RG1RE_1RC1LB_0LD1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA1LD_1LG1LE_1LC1RB_0RD1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_03 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RD_1RF0LA_1RG1LD_0RE0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LD_1LF0RA_1LG1RD_0LE0LA_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0RF_1LE1LA_1RC1LD_---0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0LF_1RE1RA_1LC1RD_---0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_05 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LB_1LA1RF_0LF1LC_1RG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RB_1RA1LF_0RF1RC_1LG1LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LG_0LA---_1RG1LF_0LE0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RG_0RA---_1LG1RF_0RE0RF_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5413_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_---1LD_0LE1RG_1LA0LF_0RG1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LA_---1RD_0RE1LG_1RA0RF_0LG1RG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_08 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LB_1RE0LE_1LA1RF_1RC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1LD1RB_1LE0RE_1RA1LF_1LC1LG_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_09 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RD1LB_1RE0LE_1LA1RF_1RC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1LD1RB_1LE0RE_1RA1LF_1LC1LG_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_10 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LA_1RE0RG_1LF0LF_0LA1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RA_1LE0LG_1RF0RF_0RA1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5413_11 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LD1LA_1LE---_1RF0RG_0LC1RE_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RD1RA_1RE---_1LF0LG_0RC1LE_0LF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5413_12 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_0RE1RF_1LA0RD_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_0LE1LF_1RA0LD_1LG0LC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5413_13 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0LD_0LE1RG_0LA0RE_1LA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD0RD_0RE1LG_0RA0LE_1RA1LE_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5413_14 : ~halts (TM_from_str "1RB1LB_1RC0RC_1LD1RF_1LF0LE_1LD1LC_0RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LC_1RD1LF_1RF0RE_1RD1RC_0LG0LA_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5413_15 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA0RG_0RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5413_16 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA0RG_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_17 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LE_0RA1RC_0RF0RE_1LF1RG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RE_0LA1LC_0LF0LE_1RF1LG_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_18 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_---0RB_1RF0RG_0RC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_---0LB_1LF0LG_0LC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_19 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0LA0RB_1RF0RG_0RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0RA0LB_1LF0LG_0LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_20 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0LC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0RC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_21 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0RC1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0LC1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_22 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_1RB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_1LB1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_23 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RF0RB_0LC0RG_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LF0LB_0RC0LG_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5413_24 : ~halts (TM_from_str "1RB1LC_1LC1LF_0LA0RD_0RB0LE_1RD1RF_1RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0RA0LD_0LB0RE_1LD1LF_1LE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
