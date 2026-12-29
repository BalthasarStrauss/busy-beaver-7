(* CTL7D_6909.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6909) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6909_00 : ~halts (TM_from_str "1RB1LD_0LC0RG_0RA0LD_1LE---_0LF1RB_1LA1RB_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_0LA0RD_1RE---_0RF1LB_1RA1LB_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_01 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RD1LC_---0LE_0RF1RE_0RG0LB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LD1RC_---0RE_0LF1LE_0LG0RB_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_02 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE0LE_0LA1LE_1RG1RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE0RE_0RA1RE_1LG1LC_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6909_03 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RC_1LE1RC_0LF1LF_0LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD0LC_1RE1LC_0RF1RF_0RB1RG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6909_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0RD_1LF0LE_1LF---_0LG0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0LD_1RF0RE_1RF---_0RG0RF_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RF_1RA1LE_0LF1RC_1LG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0LF_1LA1RE_0RF1LC_1RG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_06 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD---_1RE1RG_1LA0LF_1RD1LA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD---_1LE1LG_1RA0RF_1LD1RA_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6909_07 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD1LA_1RE1LF_0RF1LE_1LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD1RA_1LE1RF_0LF1RE_1RG0RA_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6909_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LA0LD_0RB---_1RG0LA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD1LE_0RA0RD_0LB---_1LG0RA_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6909_09 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1RE1RB_1LA0LE_0RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1LE1LB_1RA0RE_0LG0RE_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6909_10 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LF0RA_1LA0LC_1LA1RE_---0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RF0LA_1RA0RC_1RA1LE_---0RG_1RG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_11 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE0RB_1LC0LB_---1RF_1RG0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE0LB_1RC0RB_---1LF_1LG0RG_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_12 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LC1LE_1LF1RG_0LA0RE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LC_0RC1RE_1RF1LG_0RA0LE_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1LF_0LE0RE_1LB1LG_0LA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1RF_0RE0LE_1RB1RG_0RA0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_14 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LD_0LE0RE_1LA0LF_1LD---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RD_0RE0LE_1RA0RF_1RD---_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_15 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0LD_0LE0RE_1LA1LF_0RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0RD_0RE0LE_1RA1RF_0LB---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_16 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RC_1LE0RB_0LF0LD_1LG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LC_1RE0LB_0RF0RD_1RG1RG_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC0RA_0LA0LE_1LG0LF_1RG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RC0LA_0RA0RE_1RG0RF_1LG---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_0LE0RE_1LB0LG_0LA0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_0RE0LE_1RB0RG_0RA0LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6909_19 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RA_0RG1LE_---1LF_1LA1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD0LA_0LG1RE_---1RF_1RA1RG_1RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_20 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RD1LC_0RC1RE_1LB0RF_1RG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RA_1LD1RC_0LC1LE_1RB0LF_1LG1RD_---0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6909_21 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LB_1RE0RG_---0RF_1RA1RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RB_1LE0LG_---0LF_1LA1LG_1RG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_22 : ~halts (TM_from_str "1RB1LE_0RC0LA_0RD0RD_1RE---_1RF1LG_1LA0RA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_0LD0LD_1LE---_1LF1RG_1RA0LA_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_23 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_0LA0RB_1LD1LG_0RE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LF_0RA0LB_1RD1RG_0LE1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6909_24 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_1RF0LA_1LD0RD_0LG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RC1LD_1LF0RA_1RD0LD_0RG1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
