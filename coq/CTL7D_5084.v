(* CTL7D_5084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5084) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_00 : ~halts (TM_from_str "1RB1LG_0LC1RG_---1RD_0RE1RA_1LE0LF_1RG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_---1LD_0LE1LA_1RE0RF_1LG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_01 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1RE1RG_1LF0LG_1LD1LD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1LE1LG_1RF0RG_1RD1RD_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5084_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_1RE1LF_1LD1RC_0LA0LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_1LE1RF_1RD1LC_0RA0RD_0RB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_03 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0RF_1RE0RA_1LF1LB_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD0LF_1LE0LA_1RF1RB_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_04 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD1RG_1LE1LE_0LF0LE_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD1LG_1RE1RE_0RF0RE_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_05 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1RF_---1LE_1RG0LA_1RG1LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1LF_---1RE_1LG0RA_1LG1RA_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5084_06 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LB_1LF0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RB_1RF0LA_1RA0RF_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_07 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RB_0LD0RE_1LF0RC_1LA---_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD0LB_0RD0LE_1RF0LC_1RA---_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_08 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD---_1LD0LE_0LA1RF_1RE0RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD---_1RD0RE_0RA1LF_1LE0LF_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_09 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD0LG_0RE0LB_---1RF_1RC1RD_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD0RG_0LE0RB_---1LF_1LC1LD_1LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_10 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_1LE0LE_0LA1LD_0RD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_1RE0RE_0RA1RD_0LD1LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_11 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA---_1LE1RF_1LG1LD_0RG0LA_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA---_1RE1LF_1RG1RD_0LG0RA_0LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_12 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RB_0LE---_1RF0RB_0LA1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LB_0RE---_1LF0LB_0RA1RG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_13 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC0LD_0RA0LF_---1RF_1RB0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RC0RD_0LA0RF_---1LF_1LB0LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_14 : ~halts (TM_from_str "1RB1LG_0RC1RF_1RD0LA_0LE1RF_1LB1LE_1LA1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1LD0RA_0RE1LF_1RB1RE_1RA1LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_15 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD1LA_0RE---_1RG0LF_1RD0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD1RA_0LE---_1LG0RF_1LD0LG_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_16 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_17 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RE0RD_1LF1RC_0LF---_1LA1RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0LE0LD_1RF1LC_0RF---_1RA1LA_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_18 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LA1RD_---0RE_0RB0RC_1RA0LA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RA1LD_---0LE_0LB0LC_1LA0RA_0RE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0RC_1LE0RB_0LF0LC_1LA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0LC_1RE0LB_0RF0RC_1RA0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5084_20 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_---1RF_1RF0LB_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_---1LF_1LF0RB_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5084_21 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_0RE---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_0LE---_1LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5084_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5084_23 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_1RE---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_1LE---_1LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5084_24 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
