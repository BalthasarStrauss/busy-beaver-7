(* CTL7D_084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 84) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_00 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_01 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_02 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_03 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_04 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_05 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_06 : ~halts (TM_from_str "1RB0RA_0RC0LD_1RD1RA_1RE1RF_0RF---_0LG0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_1LD1LA_1LE1LF_0LF---_0RG0RF_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_07 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD1RA_1LB1LF_0LD1LD_0LG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB1RF_0RD1RD_0RG0RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD1RA_1LB1LF_0LD1LD_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_0RD1LA_1RB1RF_0RD1RD_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LB---_0LF1LD_1RA1LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RB---_0RF1RD_1LA1RG_1RG0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LD0LE_0LF1LG_1RA1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RD0RE_0RF1RG_1LA1RD_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_11 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1RA_0LE0LG_---1RF_1LB1LD_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD1LA_0RE0RG_---1LF_1RB1RD_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_084_12 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LA_0LE1LC_1LG1LF_1RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RA_0RE1RC_1RG1RF_1LC0RF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_13 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD0LF_1RE0LG_1LF---_1LC1LB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1LD0RF_1LE0RG_1RF---_1RC1RB_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_084_14 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD1LE_0LE1LF_0LF0RG_1RC1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB1RC_0RD1RE_0RE1RF_0RF0LG_1LC1RA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_084_15 : ~halts (TM_from_str "1RB0RA_1LC---_1RG0LD_1RE0LG_1RF0LC_1LE0RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC---_1LG0RD_1LE0RG_1LF0RC_1RE0LC_1RD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_16 : ~halts (TM_from_str "1RB0RA_1LC0LA_---0LD_1LE1LD_1RF0LG_1RB0RE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_---0RD_1RE1RD_1LF0RG_1LB0LE_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_084_17 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LE1RF_0RB0LF_1LG---_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RE1LF_0LB0RF_1RG---_0RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_18 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1LE1LG_1RE1RB_1RA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RB_1RE1RG_1LE1LB_1LA0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_---0LD_1LE1LB_0LF0RC_1LA1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_---0RD_1RE1RB_0RF0LC_1RA1RD_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_084_21 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RD0LB_1RE1RC_0LF1LE_---1LA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0LD0RB_1LE1LC_0RF1RE_---1RA_0RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_22 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_23 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LA_1RF0LE_0RF0LC_0LC1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD0RA_1LF0RE_0LF0RC_0RC1LG_0LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_084_24 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD0RG_1LE1LD_1LF1RB_0RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RB_0RD0LG_1RE1RD_1RF1LB_0LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
