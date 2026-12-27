(* CTL7D_5338.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5338) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_1LF0LB_1RB---_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_1RF0RB_1LB---_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_01 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1RG_1LE0RF_1LB0LD_0LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1LG_1RE0LF_1RB0RD_0RB1LA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1LG_1RD1LA_1RF0LE_1RB---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1RG_1LD1RA_1LF0RE_1LB---_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RF_1LD1RE_1LA1LE_---1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LF_1RD1LE_1RA1RE_---1LG_1LB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LE_0RE1LA_1LD1LB_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RE_0LE1RA_1RD1RB_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LD1RE_1LA1LE_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RD1LE_1RA1RE_---0LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1RE_1LA1LE_---0RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1LE_1RA1RE_---0LG_0LD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LE1LE_1LA1LE_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RE1RE_1RA1RE_---0LG_1RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LE1RE_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RE1LE_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0RA_0RE1RG_1LA1LC_1LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0LD0LA_0LE1LG_1RA1RC_1RA0LA_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5338_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_0RA1RG_1RF0RA_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_0LA1LG_1LF0LA_0LA0LD_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5338_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LB_0RA1RG_1RF0RC_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RB_0LA1LG_1LF0LC_0LA0LD_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_16 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RA1RD_1RF0RB_0LD1LE_0RC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LA1LD_1LF0LB_0RD1RE_0LC1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_17 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD1RF_1LA0RA_---1LB_1RG0LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD1LF_1RA0LA_---1RB_1LG0RF_1LB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_18 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LC_0RE0LC_1RF1LE_---0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RC_0LE0RC_1LF1RE_---0LG_1LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5338_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RE_1RE---_1LF1RA_1RE1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LE_1LE---_1RF1LA_1LE1RG_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RF_1LD1RA_1RF0LA_0RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LF_1RD1LA_1LF0RA_0LG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_1LE1LA_0RC0RG_---1RC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_1RE1RA_0LC0LG_---1LC_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5338_22 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LE1LD_1LC0LC_0RF0LB_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1RE1RD_1RC0RC_0LF0RB_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_23 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE0LD_1LB0RF_1RA---_1RD0RC_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE0RD_1RB0LF_1LA---_1LD0LC_0RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5338_24 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD---_1LD1LE_1RF1LA_1LG0RE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD---_1RD1RE_1LF1RA_1RG0LE_1LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
