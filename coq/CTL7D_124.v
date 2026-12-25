(* CTL7D_124.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 124) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_124_00 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RF_1RE1LD_---1RF_1LG0RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LF_1LE1RD_---1LF_1RG0LD_1RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_124_01 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RF_1RE1LD_---1RF_1LG0RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LF_1LE1RD_---1LF_1RG0LD_1LD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_02 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RG_1RA0LE_1RF1LE_---0LA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LG_1LA0RE_1LF1RE_---0RA_0RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_03 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_1LE0LA_0LF0LE_---1LD_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LC_0LD0LG_1RE0RA_0RF0RE_---1RD_1LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_0RG0RE_1RD0RF_0LF0LB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA---_0LG0LE_1LD0LF_0RF0RB_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0LB_1RE0LD_0LF0RA_0RG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0RB_1LE0RD_0RF0LA_0LG0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_06 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1LF_0RF1LE_0RG0LC_0LE0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA1RF_0LF1RE_0LG0RC_0RE0LE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_07 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RE_0LE0LD_0LF0RA_0RG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA1LE_0RE0RD_0RF0LA_0LG0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_08 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD0RD_1LE0RA_1LG0LF_0LC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD0LD_1RE0LA_1RG0RF_0RC0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LB_0RE0LE_1RF0LG_0LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RB_0LE0RE_1LF0RG_0RA1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_1RF0LA_1RA1RF_0RG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD---_1LF0RA_1LA1LF_0LG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RB_0LF1RA_1LG0RD_0LF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LB_0RF1LA_1RG0LD_0RF1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_124_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1RE1LG_1LA0RB_0RE1RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD---_1LE1RG_1RA0LB_0LE1LD_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LE_1LE0LB_0LA1RG_---0LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0RE_1RE0RB_0RA1LG_---0RG_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD1RG_1LE---_1LF0LE_0LA0RE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD1LG_1RE---_1RF0RE_0RA0LE_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_15 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_1LE0LE_0RF1LF_1RA0LD_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_1RE0RE_0LF1RF_1LA0RD_0LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_16 : ~halts (TM_from_str "1RB1LB_0LC0RA_1LE0RD_1RC0RF_0RB0LF_1RG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LA_1RE0LD_1LC0LF_0LB0RF_1LG---_1RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_124_17 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RE1LD_1LE1LC_1RF0RA_---0RD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_1LE1RD_1RE1RC_1LF0LA_---0LD_0LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_18 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RE1LD_1RE0RG_0RF0LB_1LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LE1RD_1LE0LG_0LF0RB_1RC1LG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_19 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LA0RD_1RE---_1RF0LA_1RC1RG_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RA0LD_1LE---_1LF0RA_1LC1LG_0LF1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_20 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LA0RD_1RE---_1RF0LG_1RC1RG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RA0LD_1LE---_1LF0RG_1LC1LG_0LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_21 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LF0LD_1RA1LE_1LC1LE_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1RF0RD_1LA1RE_1RC1RE_1RA1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_22 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RA_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_124_23 : ~halts (TM_from_str "1RB1LB_0RC---_0RD1LD_0RE0LG_1RF1RD_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_0LD1RD_0LE0RG_1LF1LD_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_124_24 : ~halts (TM_from_str "1RB1LB_0RC---_1RD1RE_1RE1LF_1RF0RA_1RG0LF_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD1LE_1LE1RF_1LF0LA_1LG0RF_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
