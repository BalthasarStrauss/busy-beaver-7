(* CTL7D_5372.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5372) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_1LG0LE_0LC0LB_0LF1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_1RG0RE_0RC0RB_0RF1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_1LG0LE_1LA0LB_0LF1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_1RG0RE_1RA0RB_0RF1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5372_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0LF_0LE0RD_1RF---_1LB0LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD0RF_0RE0LD_1LF---_1RB0RA_1RC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_1LF0LB_0RA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_1RF0RB_0LA---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_1RF0LE_0LF0LB_0RC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_1LF0RE_0RF0RB_0LC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5372_05 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1RG_1LE0RF_1LB0LD_0LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1LG_1RE0LF_1RB0RD_0RB1LA_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LC_0RC1LA_0RG0RF_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1RC_0LC1RA_0LG0LF_1LA0RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_0RE1LA_1LD1LB_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_0LE1RA_1RD1RB_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RF_1LE1LG_1LA1LE_---0RD_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LF_1RE1RG_1RA1RE_---0LD_0LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5372_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0LA_1RE0RB_1RF1RE_1LC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA0RA_1LE0LB_1LF1LE_1RC0LG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5372_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_0RE1LB_0LB1RG_1RE1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_0LE1RB_0RB1LG_1LE1LA_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF0LD_1RA0LB_1RA1RD_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RF0RD_1LA0RB_1LA1LD_1RG1RC_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5372_13 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RA0LD_1LC0RA_0RC0LF_1RC1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LA0RD_1RC0LA_0LC0RF_1LC1RB_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5372_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RC_1LD1RE_1LA0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LC_1RD1LE_1RA0RE_1LG---_1LA0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5372_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LB_1RA0LC_1RG1LF_0LE1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RB_1LA0RC_1LG1RF_0RE1LD_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0LD_1LE0LA_1LA0RF_1RG---_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD0RD_1RE0RA_1RA0LF_1LG---_0LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RA_0LA0RD_0LF1LA_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LA_0RA0LD_0RF1RA_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RA_0LA0RD_0LF1LA_1LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LA_0RA0LD_0RF1RA_1RB1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5372_19 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD1RC_1LE0RF_1LA0LB_1LF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD1LC_1RE0LF_1RA0RB_1RF1LG_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_20 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD1RG_1LA0RF_1LG0LD_0LC---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD1LG_1RA0LF_1RG0RD_0RC---_1LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LA0RA_1RC0LA_1RG---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RA0LA_1LC0RA_1LG---_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RA_1LA0RA_0LF0LA_0RB1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LA_1RA0LA_0RF0RA_0LB1LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5372_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_0LE---_0LA1LE_1LA1RF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_0RE---_0RA1RE_1RA1LF_0LC0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5372_24 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD---_0RE1RA_1RF0RG_1LA1RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD---_0LE1LA_1LF0LG_1RA1LD_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
