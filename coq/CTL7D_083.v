(* CTL7D_083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 83) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_083_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD0LD_1RE1LD_1LF0RF_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD0RD_1LE1RD_1RF0LF_1RA0RC_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1LA0LC_1LC0RA_0RF1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1RA0RC_1RC0LA_0LF1RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1LA0LC_1LC0RA_0RF1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1RA0RC_1RC0LA_0LF1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1RE1LD_0RD1LF_1RB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1LE1RD_0LD1RF_1LB0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_083_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RE_0LF1LC_0RD0LD_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LE_0RF1RC_0LD0RD_1RA0LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_083_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RE_0LF1LC_1LA0LD_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LE_0RF1RC_1RA0RD_1RA0LB_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_06 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD0LA_0LE---_1RF1LE_1LA0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD0RA_0RE---_1LF1RE_1RA0LG_1LA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RG_1RE1RB_1RF0LA_1LG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD0LG_1LE1LB_1LF0RA_1RG---_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_0LA0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_0RA0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_09 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1LF_1RE1RG_0LC0RA_1LE0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1RF_1LE1LG_0RC0LA_1RE0LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_10 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_0RE0LE_0RE0LF_1LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_0LE0RE_0LE0RF_1RB1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_11 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RC_0RB0LE_0LA0LF_1RD1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LC_0LB0RE_0RA0RF_1LD1RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_12 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RC_0RB0LE_0LA1LF_1RC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LC_0LB0RE_0RA1RF_1LC0LA_1RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_13 : ~halts (TM_from_str "1RB0LG_1RC1RC_1RD0RF_1LE---_0RA1LF_1LA0LE_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1LD0LF_1RE---_0LA1RF_1RA0RE_0RF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RB_1LF1LE_1RA0RF_0LA0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LB_1RF1RE_1LA0LF_0RA0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_15 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RG_1LF0RE_0LE1LA_---0LB_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LG_1RF0LE_0RE1RA_---0RB_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_16 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_1LF1LE_0RA1LD_0RB1RF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_1RF1RE_0LA1RD_0LB1LF_1RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_17 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1LD_0LE0RF_1LB1LG_1RA0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1RF1RD_0RE0LF_1RB1RG_1LA0LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_18 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LC_0RE1LF_1RE1RA_0LE---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RD1RC_0LE1RF_1LE1LA_0RE---_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_19 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD0LD_1LE0LC_1RA0RD_0RG---_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD0RD_1RE0RC_1LA0LD_0LG---_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0RE0LF_1RE1LA_1LA0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_---1RD_0LE0RF_1LE1RA_1RA0RG_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_21 : ~halts (TM_from_str "1RB0RA_0RC---_0RD0RF_1LE1LF_1RC0LC_1RG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_0LD0LF_1RE1RF_1LC0RC_1LG1LA_1RD0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_22 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RA_0LE0LD_1LF0RD_1LG0LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LA_0RE0RD_1RF0LD_1RG0RD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_23 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1RA_0LE0LD_1RD1LF_1LG0LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1LD1LA_0RE0RD_1LD1RF_1RG0RD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_083_24 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE0LG_0LF0LB_1RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_0RD0LF_1RE0RG_0RF0RB_1LA0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
