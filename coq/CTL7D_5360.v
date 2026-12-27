(* CTL7D_5360.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5360) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1LA_1LD1RE_0LA1LF_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1RA_1RD1LE_0RA1RF_---1RG_0LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_01 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD0RF_1LE0RC_0LA0LD_0RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1LD0LF_1RE0LC_0RA0RD_0LG0RE_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0RF_1LE1LD_0RA0LA_---0RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0LF_1RE1RD_0LA0RA_---0LG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1RF_1LE1LD_0RD0LA_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1LF_1RE1RD_0LD0RA_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_04 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LB_0RE1LB_1LA0RF_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RB_0LE1RB_1RA0LF_1LG0RE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_---1RD_1LA0LA_0RC1RF_1RB1RG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---1LD_1RA0RA_0LC1LF_1LB1LG_0LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5360_06 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD0LE_1LB0RC_0LF0LA_---1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD0RE_1RB0LC_0RF0RA_---1LG_1RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RG_---0LE_0RC1LE_1RC1LB_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LG_---0RE_0LC1RE_1LC1RB_0LE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD1RG_1LB1RE_0RA0LF_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD1LG_1RB1LE_0LA0RF_1RA1RF_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5360_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RE_0LF1LC_0LE0RB_0RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1LE_0RF1RC_0RE0LB_0LG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LE1LE_0LF1RA_0RA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RE1RE_0RF1LA_0LA0LD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LG1LE_0LF1RA_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RG1RE_0RF1LA_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5360_12 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA1RE_0LF1LC_0LE0RB_0RG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA1LE_0RF1RC_0RE0LB_0LG1RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LD_1RE0LE_1RF0LD_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RD_1LE0RE_1LF0RD_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5360_14 : ~halts (TM_from_str "1RB1LE_0LB0RC_1LD1RA_1LA0LG_0RB0RF_---1RC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1RD1LA_1RA0RG_0LB0LF_---1LC_1RD0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_15 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LE1LD_0RB1RD_1LA0LF_0LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RE1RD_0LB1LD_1RA0RF_0RG0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_16 : ~halts (TM_from_str "1RB1LE_0LC1RC_0LG1RD_0RE0RC_1LE0LF_1RA1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_0RG1LD_0LE0LC_1RE0RF_1LA1RF_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RB1LA_1LE1RF_0LC1LC_---1RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1LB1RA_1RE1LF_0RC1RC_---1LG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5360_18 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1RE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1LE_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RE_1LA---_0LA0LF_1LA1RD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LE_1RA---_0RA0RF_1RA1LD_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_20 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LA1LA_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RA1RA_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LA1RE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RA1LE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LE1LA_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RE1RA_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LE1LA_1LF1RD_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RE1RA_1RF1LD_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5360_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1LE1LE_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LG_1RE1RE_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
