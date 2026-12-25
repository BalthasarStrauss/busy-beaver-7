(* CTL7D_141.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 141) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_141_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RB_1RE1LA_0LA1RD_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LB_1LE1RA_0RA1LD_0LG1RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_141_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RB_1RE1LA_0LA1RD_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LB_1LE1RA_0RA1LD_1LG0RB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_141_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RB_1RE1LA_0LA1RD_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LB_1LE1RA_0RA1LD_1LG1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RG_1LE---_1LB0LC_1RB0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LG_1RE---_1RB0RC_1LB0RD_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_141_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RB_1RE1LA_0LA1RD_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LB_1LE1RA_0RA1LD_1LG1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LC_1RE0LA_0LC1LA_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1RC_1LE0RA_0RC1RA_1LD1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD1LC_0LB1LA_0LF1RG_1RA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD1RC_0RB1RA_0RF1LG_1LA---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD1LC_0LB1LA_1LF1RG_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD1RC_0RB1RA_1RF1LG_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_141_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1RF_1LE0LG_0LA0LD_0RB---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD1LF_1RE0RG_0RA0RD_0LB---_1LE0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RD_1RF0LA_1LD0LA_1RE1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LD_1LF0RA_1RD0RA_1LE1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LF_1LD0LA_---0LC_1RB1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RF_1RD0RA_---0RC_1LB1LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_141_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_0LA---_1LF0LA_1RG1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_0RA---_1RF0RA_1LG1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_141_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LC---_1LF0LA_1RG1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RC---_1RF0RA_1LG1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_13 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0LB_1LA0RG_1LF0LC_0LB1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD0RB_1RA0LG_1RF0RC_0RB1LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_14 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0RA_0LE---_1RF1LA_0LB0RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_0LD0LA_0RE---_1LF1RA_0RB0LG_0LE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_15 : ~halts (TM_from_str "1RB1LE_1RC1LC_0LD1RG_1LF0LA_1LD1LE_1LB1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_0RD1LG_1RF0RA_1RD1RE_1RB1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_141_16 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0LA_1LA0LG_0LB0LF_0RC1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1LD0RA_1RA0RG_0RB0RF_0LC1RF_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_17 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD---_0LE1LE_0RF0LD_0RG0LC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD---_0RE1RE_0LF0RD_0LG0RC_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_18 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RF_1LB0LD_1LG0LA_0RB1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD1LF_1RB0RD_1RG0RA_0LB1RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_19 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RF_1LB0LD_1LG0LA_0RB1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD1LF_1RB0RD_1RG0RA_0LB1RE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_20 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD0LE_1LB1RG_1RF0LA_1LC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD0RE_1RB1LG_1LF0RA_1RC1LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_141_21 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RE_1LG1LC_0RB0LF_1LA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LE_1RG1RC_0LB0RF_1RA1LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RG_1LE---_1LB0LC_1LC0LA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LG_1RE---_1RB0RC_1RC0RA_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_23 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0LA_1LA1LD_1RD0LE_1RG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0RA_1RA1RD_1LD0RE_1LG0LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_141_24 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0LA_0LE---_1RF0LE_1LA1LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0RA_0RE---_1LF0RE_1RA1RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
