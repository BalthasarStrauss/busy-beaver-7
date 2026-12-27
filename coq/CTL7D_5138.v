(* CTL7D_5138.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_00 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA1RF_0RE1LE_0LB0LA_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1RA1LF_0LE1RE_0RB0RA_1LG1RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_01 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1LG_1RE0LF_1LF1RE_0LA1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1RG_1LE0RF_1RF1LE_0RA1RA_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_02 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RF0LD_1LE1RB_1LB0RD_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_0LF0RD_1RE1LB_1RB0LD_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LE1LC_1RF1LA_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RE1RC_1LF1RA_0LG1LB_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_04 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RE1LE_0LB0LA_---0LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LE1RE_0RB0RA_---0RG_0RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0LE_---1LE_1LF1LA_1RG1RC_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0RE_---1RE_1RF1RA_1LG1LC_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_---1RD_1LA1RG_1LF0LA_1RC0RA_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_---1LD_1RA1LG_1RF0RA_1LC0LA_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RD_1RE1LA_1LF0RD_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LD_1LE1RA_1RF0LD_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RE_0LA0LD_0LF0LG_1LC1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LE_0RA0RD_0RF0RG_1RC1RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RA_1LA1LC_1LE0LF_1LG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LA_1RA1RC_1RE0RF_1RG1RE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RA_1LC1RB_0LA0LF_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1LA_1RC1LB_0RA0RF_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1RE1RF_1LA1LE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1LE1LF_1RA1RE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5138_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD1RC_1LA1RF_1LA0LA_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD1LC_1RA1LF_1RA0RA_0LG1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LB1LA_0RG0RC_1LF0LA_1LA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RB1RA_0LG0LC_1RF0RA_1RA1LF_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5138_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1RA_0LA0RG_---1LF_1LD0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD1LA_0RA0LG_---1RF_1RD0RG_0RB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5138_15 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LF_1LA1RF_1LA0LA_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1LD0RF_1RA1LF_1RA0RA_0LG1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5138_16 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RD_1LA0RA_0LF0LD_---1LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LD_1RA0LA_0RF0RD_---1RG_1RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_17 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LA_1LD1LA_1LF1LC_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RA_1RD1RA_1RF1RC_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5138_18 : ~halts (TM_from_str "1RB1LF_0LC0RB_0RD1LA_0LE0RD_1RA0LG_1LB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LB_0LD1RA_0RE0LD_1LA0RG_1RB0RD_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_19 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0LC_1RE---_1LF0RA_1RE1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD0RC_1LE---_1RF0LA_1LE1RG_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_20 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD1LD_1RE---_1LF0RA_1RE1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD1RD_1LE---_1RF0LA_1LE1RG_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_21 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RA_1LE1RB_1LA0LF_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LA_1RE1LB_1RA0RF_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_22 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD---_1RE0RG_1LE1LA_0LG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD---_1LE0LG_1RE1RA_0RG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5138_23 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_1RC0LE_0LD1LA_0LG0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE1RD_1LC0RE_0RD1RA_0RG0LD_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5138_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LC_1LA0LA_1RB1LE_0LG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RC_1RA0RA_1LB1RE_0RG1RF_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
