(* CTL7D_6510.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6510) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_00 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD1LE_0RF0LC_1LD0LB_---1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD1RE_0LF0RC_1RD0RB_---1LG_1LA0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_01 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RF_1LA0LD_0RD0LC_1RG---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LF_1RA0RD_0LD0RC_1LG---_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_02 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LD_1LE1LF_1RA1RG_1LC1RC_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RD_1RE1RF_1LA1LG_1RC1LC_0LF0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LF1RD_0RG1LE_---0LB_1LA0LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RF1LD_0LG1RE_---0RB_1RA0RB_1LF0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD---_1RF0LE_0RG0LF_1RE0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD---_1LF0RE_0LG0RF_1LE0LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_05 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1LC_1RA0LC_0RD1RF_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1RC_1LA0RC_0LD1LF_1LG0LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RG0RD_1LF0LE_1LF0RC_1RD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LG0LD_1RF0RE_1RF0LC_1LD0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RA0RD_0LB0LE_1LD1RG_1RE1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LA0LD_0RB0RE_1RD1LG_1LE1LD_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_08 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RD1RC_1LE0LE_0LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1LD1LC_1RE0RE_0RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LE0LD_1RA1LG_1RE0RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RE0RD_1LA1RG_1LE0LE_1RF0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_10 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1LB_0LG0RE_1LA0LF_1LE1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1RB_0RG0LE_1RA0RF_1RE1RC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_11 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RD_0RE0LE_1LG1LF_1LD---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1LD_0LE0RE_1RG1RF_1RD---_1LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_---0LD_1RE1LD_1RC1RF_0RA0LC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_---0RD_1LE1RD_1LC1LF_0LA0RC_1LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_13 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_---1RE_1LF0LF_1RC1LE_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RB0LA_---1LE_1RF0RF_1LC1RE_1LE1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6510_14 : ~halts (TM_from_str "1RB1LA_0LC0RE_1LD1LB_1LE1LC_1RF1RG_---0RB_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_1RD1RB_1RE1RC_1LF1LG_---0LB_0RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_15 : ~halts (TM_from_str "1RB1LB_0LC1LD_1LF1LD_1RE0RE_1LA0RD_0LG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_1RF1RD_1LE0LE_1RA0LD_0RG---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_16 : ~halts (TM_from_str "1RB1LB_0LC1RG_0RF0LD_1LE1RC_1RE0RA_0LD0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_0LF0RD_1RE1LC_1LE0LA_0RD0LC_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_17 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0LD_0LE0LC_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0RD_0RE0RC_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_18 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0RA_1LA1LG_---0RF_1LG1RA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0LA_1RA1RG_---0LF_1RG1LA_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_19 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LA_1RA1RE_0LG1RF_1RD0RE_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD0RA_1LA1LE_0RG1LF_1LD0LE_0LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_20 : ~halts (TM_from_str "1RB1LC_1LB1RC_---0LD_1LG0RE_1LF0RD_0LD0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_---0RD_1RG0LE_1RF0LD_0RD0RA_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_21 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RA0RE_0LC0RA_0LG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LA0LE_0RC0LA_0RG1LE_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_22 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE0LD_1LE---_0RF1RG_0LB1RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE0RD_1RE---_0LF1LG_0RB1LE_0LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6510_23 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE0RB_1LC0LB_---1RF_1RG0RE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE0LB_1RC0RB_---1LF_1LG0LE_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6510_24 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD1LD_---0LE_1LG0RF_1LB0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RD1RD_---0RE_1RG0LF_1RB0LE_1LF0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
