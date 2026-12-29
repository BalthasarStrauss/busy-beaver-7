(* CTL7D_6545.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6545) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6545_00 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RD1LB_0LD1LE_---1RF_0LG1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1LD1RB_0RD1RE_---1LF_0RG1LA_0LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_01 : ~halts (TM_from_str "1RB1LG_1LC1RE_---0LD_1RA1LD_0RF0LB_1LB1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---0RD_1LA1RD_0LF0RB_1RB1LF_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6545_02 : ~halts (TM_from_str "1RB1RA_0RC0RB_0LC1LD_1LE0LG_1LF---_1RA1LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_0RC1RD_1RE0RG_1RF---_1LA1RG_1RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD0LB_1RA1LG_0RF---_1RC0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD0RB_1LA1RG_0LF---_1LC0LA_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LE0RF_0LG1LC_1RB---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD0RE_1RE0LF_0RG1RC_1LB---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_05 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0RE_1LC0LF_1RF0LF_1LE1LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0LE_1RC0RF_1LF0RF_1RE1RG_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_06 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_1LA1LB_1LA0RF_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_1RA1RB_1RA0LF_1LA---_1RD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_07 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RF1RD_1LB0RG_0LB0RC_0RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LF1LD_1RB0LG_0RB0LC_0LA0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6545_08 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LF0LD_1LE0RA_0LB1LE_1LG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RF0RD_1RE0LA_0RB1RE_1RG1LD_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_09 : ~halts (TM_from_str "1RB1RC_1RC0LC_1RD0RD_1RE1RG_0LF---_0LB1LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RC_1LD0LD_1LE1LG_0RF---_0RB1RF_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RD_0LE0RC_1RF0LD_0LF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LD_0RE0LC_1LF0RD_0RF1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_11 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LD_0LB0LE_1LD0LF_0LG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RD_0RB0RE_1RD0RF_0RG1LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1LB_1RA---_0RF0LC_1LB0RD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD1RB_1LA---_0LF0RC_1RB0LD_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1LD_1LA0LB_0RF0LC_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD1RD_1RA0RB_0LF0RC_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_14 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD---_0RA0RG_1LF0LB_1RG1LE_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD---_0LA0LG_1RF0RB_1LG1RE_0LE1LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_15 : ~halts (TM_from_str "1RB1RF_0LC0LD_0RD1LB_1LA0RE_1RA---_0RG0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0LD1RB_1RA0LE_1LA---_0LG0RC_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_16 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG1RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG1LA_1RD0LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1RD_0LE0RC_1RA0LD_1RB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1LD_0RE0LC_1LA0RD_1LB1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6545_18 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA1LD_0LC1RF_1RA0RB_---0LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LA1RD_0RC1LF_1LA0LB_---0RA_1RF0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_19 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RD1LD_1RE0RA_1LC1LF_0LE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_0LD1RD_1LE0LA_1RC1RF_0RE1RE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6545_20 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0RA_1LE0LE_0RB0LD_1RC0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0LA_1RE0RE_0LB0RD_1LC0RC_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_21 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RD_0LE0RC_1RF0LD_1RB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LD_0RE0LC_1LF0RD_1LB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6545_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_0LF0RC_0LF---_1RA0LD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_0RF0LC_0RF---_1LA0RD_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
