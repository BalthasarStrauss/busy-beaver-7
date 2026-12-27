(* CTL7D_5895.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5895) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LC0RC_1LF0LG_0RB0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RC0LC_1RF0RG_0LB0RC_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0RE0LF_---0RB_1RG0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0LE0RF_---0LB_1LG0RG_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_1LE1LG_1LF1RD_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB0RD_1RE1RG_1RF1LD_1RA0LA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE1LD_0LC0LF_0RB---_1LA0RG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE1RD_0RC0RF_0LB---_1RA0LG_1LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5895_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_---1LD_1LE0LF_1RA1RG_0RE1LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_---1RD_1RE0RF_1LA1LG_0LE1RG_0LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_0LE0LC_1RA0RA_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_0RE0RC_1LA0LA_1LG1LC_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5895_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LF0LD_1RE1LB_1RA0RE_1LG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_0RF0RD_1LE1RB_1LA0LE_1RG1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_07 : ~halts (TM_from_str "1RB0RF_1RC0RF_1RD0LF_1LE0RD_1LG1LC_---1RD_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1LD0RF_1RE0LD_1RG1RC_---1LD_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_08 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_0RC0LD_---0LA_1LG1RF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_0LC0RD_---0RA_1RG1LF_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5895_09 : ~halts (TM_from_str "1RB0RG_0LC---_0LF1LD_0RE1LE_0LF0RD_1RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RF1RD_0LE1RE_0RF0LD_1LG0RC_1LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_10 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD0LD_0RE1LC_0RF1RE_1RA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD0RD_0LE1RC_0LF1LE_1LA0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_11 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD0LA_0LE---_0RE1RF_1LG0RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1RD0RA_0RE---_0LE1LF_1RG0LB_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA0LB_---1LE_0RA1RF_1RG0LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA0RB_---1RE_0LA1LF_1LG0RG_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE1RA_0LD1RE_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE1LA_0RD1LE_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_14 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LA0LD_0RF0LE_0LC1LC_1RA---_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RA0RD_0LF0RE_0RC1RC_1LA---_0RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_15 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD0RD_1LE1RA_1LA0LF_1LB---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_0RD0LD_1RE1LA_1RA0RF_1RB---_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_16 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RC_1RE1LE_0LA0LF_1LG1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD1LC_1LE1RE_0RA0RF_1RG1RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_17 : ~halts (TM_from_str "1RB0RG_1LC---_0LC1RD_1RE0LD_0RB0RF_1LF0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RC1LD_1LE0RD_0LB0LF_1RF0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_18 : ~halts (TM_from_str "1RB0RG_1LC---_0LC1RD_1RE1RE_0RB0RF_1LF0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RC1LD_1LE1LE_0LB0LF_1RF0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_19 : ~halts (TM_from_str "1RB0RG_1LC---_0RF1LD_1LE0LD_1LC0LA_0RD1RF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LF1RD_1RE0RD_1RC0RA_0LD1LF_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_20 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RA1LD_1RC1RE_1LB0RD_0LB0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0LA1RD_1LC1LE_1RB0LD_0RB0RD_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0LB0RE_1RF---_1LB0RG_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5895_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_1LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
