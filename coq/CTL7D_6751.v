(* CTL7D_6751.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6751) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6751_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1LE1RC_0RG0LF_0LG1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LE_1RE1LC_0LG0RF_0RG1LF_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_01 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB0RF_1LB0LG_1RC---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB0LF_1RB0RG_1LC---_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1LE_0LE0RB_1LF1RF_0RD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1RE_0RE0LB_1RF1LF_0LD0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_03 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LA_0RD1RE_0RF0LF_0LA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1LD1RA_0LD1LE_0LF0RF_0RA0LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6751_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE1RD_0LF0LG_1LG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE1LD_0RF0RG_1RG---_0LB1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6751_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1LE0RB_1RA0LF_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1RE0LB_1LA0RF_1LF1RG_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_0RC0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_07 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LD0LC_1RD0RE_1LF1RF_1LB0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RD0RC_1LD0LE_1RF1LF_1RB0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6751_08 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RD0LB_---1RE_1RF0RG_0RA1RE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LD0RB_---1LE_1LF0LG_0LA1LE_0LC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_09 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_1RE1LD_0RC0RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RA0RD_1LE1RD_0LC0LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6751_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD1LC_1RA0LC_---1RF_0LC0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD1RC_1LA0RC_---1LF_0RC0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_1LE1LB_1LF1LE_0RC---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_1RE1RB_1RF1RE_0LC---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_12 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---1LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_13 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD1LD_0RE1RE_---0RF_1LF1RA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD1RD_0LE1LE_---0LF_1RF1LA_0LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_14 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RA_1LE0RD_1RF1LE_---0RG_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0LA_1RE0LD_1LF1RE_---0LG_0RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6751_15 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1LA0LC_1LA0LF_1LB0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RE1RD_1RA0RC_1RA0RF_1RB0RG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6751_16 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LF1LD_1LA0RE_---1LB_1LA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RF1RD_1RA0LE_---1RB_1RA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_17 : ~halts (TM_from_str "1RB1RA_0LC1RE_0RD0LB_1RA---_1LC0RF_0RG0RA_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0LD0RB_1LA---_1RC0LF_0LG0LA_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_18 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD0LE_1LC---_0RA0LF_1LG0LA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD0RE_1RC---_0LA0RF_1RG0RA_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6751_19 : ~halts (TM_from_str "1RB1RA_0RC0LE_0RD1LC_1LD1LE_1RF0LE_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_0LD1RC_1RD1RE_1LF0RE_1LG0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_20 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LC1LD_0RA1LB_---0LF_0LG1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RC1RD_0LA1RB_---0RF_0RG1RF_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LD1LE_1LB0RD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RD1RE_1RB0LD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_22 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_1RE1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_1LE1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_23 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1LG_1RE0LF_1RF0RB_1LD1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD1RG_1LE0RF_1LF0LB_1RD1LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6751_24 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE1LF_1RA0LC_---1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE1RF_1LA0RC_---1RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
