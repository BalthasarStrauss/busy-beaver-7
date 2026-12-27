(* CTL7D_3038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LC1RF_1LD0RE_---1RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RC1LF_1RD0LE_---1LG_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LG_1LE0RA_0LE0LF_0LA1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD1RG_1RE0LA_0RE0RF_0RA1LD_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3038_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LC1LD_1RG0RA_0LF0LE_0LD1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RC1RD_1LG0LA_0RF0RE_0RD1RE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RB1LA_1RD0LA_1RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LB1RA_1LD0RA_1LG1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RA0LE_0LD0LF_0LG---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LA0RE_0RD0RF_0RG---_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3038_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0LD_1RB1RD_0RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0RD_1LB1LD_0LG0RE_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RD_0RF0LA_0LB1LA_1LG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LD_0LF0RA_0RB1RA_1RG0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_1LE---_1LF1LA_0RC1LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD0LG_1RE---_1RF1RA_0LC1RF_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1RF_1LD1RA_1RC0LA_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD1LF_1RD1LA_1LC0RA_0LE1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_---0LA_1RF1LD_1LG0RB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_---0RA_1LF1RD_1RG0LB_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LB_1LE1LE_1LA0LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RB_1RE1RE_1RA0RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_---1RE_0LG1LF_1LE0RB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_---1LE_0RG1RF_1RE0LB_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3038_12 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD0RG_1RE0RA_1LF1RC_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD0LG_1LE0LA_1RF1LC_1RA0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RC1LA_0LA1LE_1LC0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1RA_0LC1RA_0RA1RE_1RC0RG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_14 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LE1RD_0RE1RG_1LF0RA_1LA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0RE1LD_0LE1LG_1RF0LA_1RA0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_15 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD0RE_1LC---_1RG0LF_1LE1LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1RD0LE_1RC---_1LG0RF_1RE1RG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_16 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1LB0LA_1RD0RE_0RG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LE_1RB0RA_1LD0LE_0LG---_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_17 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RF_1LE1RA_0LA1LE_1RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD1LF_1RE1LA_0RA1RE_1LD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3038_18 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0RG_1RE0LE_1LA1LE_0LE1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_0LD0LG_1LE0RE_1RA1RE_0RE1LC_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_19 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RE_1RE1RG_1RC1RE_0LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LE_1LE1LG_1LC1LE_0RA1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3038_20 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RG_0LE1LA_0RA1LE_1RC0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD0LG_0RE1RA_0LA1RE_1LC0RE_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_21 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1RB_1LB1LG_1LA0LA_0RE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1LB_1RB1RG_1RA0RA_0LE0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_22 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1RE---_1LF1LA_0RE1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1LE---_1RF1RA_0LE1RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_23 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RF_0RE1LF_1LC0RG_0LA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LF_0LE1RF_1RC0LG_0RA1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3038_24 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RA_1LE1LE_0LF1LD_1RF0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD0LA_1RE1RE_0RF1RD_1LF0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
