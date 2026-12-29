(* CTL7D_6881.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6881) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_1LA0RE_1RF0RB_1RC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_1RA0LE_1LF0LB_1LC0LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_01 : ~halts (TM_from_str "1RB1LC_0LC1LG_1RD0LB_1LA0RE_0RE1RF_0RD---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RG_1LD0RB_1RA0LE_0LE1LF_0LD---_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_02 : ~halts (TM_from_str "1RB1LC_0RC1LD_1RD1RC_0RE0LF_1LE1LB_---0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1LD1LC_0LE0RF_1RE1RB_---0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LG_0LF0RE_1RA---_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RG_0RF0LE_1LA---_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_04 : ~halts (TM_from_str "1RB1LC_1LA---_1RC0RD_0RE1LE_0LA1RF_1RE1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LC0LD_0LE1RE_0RA1LF_1LE1LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_05 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LF_1RF0RE_0LC0LF_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_0LD0RF_1LF0LE_0RC0RF_1RE1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6881_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD0LA_0RE0RA_---1RF_1RG1RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD0RA_0LE0LA_---1LF_1LG1LF_1RA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6881_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LD_1LA1RD_0LC0RF_1RG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RD_1RA1LD_0RC0LF_1LG0LB_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA1LA_---1RE_1RF1RE_0RG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA1RA_---1LE_1LF1LE_0LG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_09 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LE_1RE0LA_1RF1RD_0RA1RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1RE_1LE0RA_1LF1LD_0LA1LG_0LD0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_10 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LF_1RE1RG_1LA1RF_0RB0LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RF_1LE1LG_1RA1LF_0LB0RA_1LC0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6881_11 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0RG_1RE0RA_1LF1RE_0LB1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0LG_1LE0LA_1RF1LE_0RB1RF_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_12 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD---_0RF0LE_0LD0LB_0RA1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD---_0LF0RE_0RD0RB_0LA1LG_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_13 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0LE_0RF0LA_1LB0RA_1LE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB0RE_0LF0RA_1RB0LA_1RE0LG_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_14 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RD1LC_---0LB_0RF1RE_0RG0LB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LD1RC_---0RB_0LF1LE_0LG0RB_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_15 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LE_0LA1LE_1RG1RC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RE_0RA1RE_1LG1LC_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_16 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_1LE0LA_0RD1RF_1RC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD1LE_1RE0RA_0LD1LF_1LC1RG_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6881_17 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA0LD_0RB---_1RG0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD1LE_0RA0RD_0LB---_1LG0RG_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_18 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD1LA_1RE1RF_1LA0LC_0RC1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD1RA_1LE1LF_1RA0RC_0LC1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6881_19 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1RC_0LE1LF_0RA1LE_1LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD1LC_0RE1RF_0LA1RE_1RG0LG_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1LC_1LA0LE_---0LF_0RG1LF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1RC_1RA0RE_---0RF_0LG1RF_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6881_21 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD0LF_1RE1RB_1LA0LE_0RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD0RF_1LE1LB_1RA0RE_0LG0RE_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6881_22 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1RE1RB_1LA0LE_0RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1LE1LB_1RA0RE_0LA0LG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_23 : ~halts (TM_from_str "1RB1LD_1LB0LC_1RD1RE_1RA0LE_0RG1RF_0RB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_1LD1LE_1LA0RE_0LG1LF_0LB0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6881_24 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1RG1LE_1LA0RF_1LF1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1LG1RE_1RA0LF_1RF1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
