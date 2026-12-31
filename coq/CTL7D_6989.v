(* CTL7D_6989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1LC_0RG1RE_0RB1RF_1LA1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA1RC_0LG1LE_0LB1LF_1RA1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6989_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LD_1RF1LE_0RC0RA_1RB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RD_1LF1RE_0LC0LA_1LB0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6989_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC1RA_1LB1LE_1LF1LG_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC1LA_1RB1RE_1RF1RG_0LA1LA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_03 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0RB1RC_---0RF_0RD0RG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0LB1LC_---0LF_0LD0LG_0RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LE1LE_1LC0LF_0RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RE1RE_1RC0RF_0LB0RG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RB0LE_1RC1LC_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LB0RE_1LC1RC_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD1LA_1LE1RD_0LA1RG_1RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD1RA_1RE1LD_0RA1LG_1LG---_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6989_07 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RB_1RE1LB_1LA0LE_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LB_1LE1RB_1RA0RE_0RE1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_08 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RF0LD_1RE1LA_0RE1RC_0LA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LF0RD_1LE1RA_0LE1LC_0RA0LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1RB---_1LE0RB_1RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1RD_1LB---_1RE0LB_1LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_11 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD1RF_1RE0RB_1LF---_0RC1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD1LF_1LE0LB_1RF---_0LC1LA_0RB1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LC_0LE0RE_1RF0RA_1RD0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RC_0RE0LE_1LF0LA_1LD0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1RC_0LF0LE_1LG0LC_1LA---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD1LC_0RF0RE_1RG0RC_1RA---_0RC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_14 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RD_0RA1LE_1LG0LF_1LC0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_0RD0LD_0LA1RE_1RG0RF_1RC0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_15 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LC_1LE1LA_1LC0LF_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1LD0RC_1RE1RA_1RC0RF_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6989_16 : ~halts (TM_from_str "1RB0RB_1LC---_0LF1RD_0RG1RE_0RC1RG_0LA1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RF1LD_0LG1LE_0LC1LG_0RA1RF_0LA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_17 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0LA_0RE0LE_0LF0RF_1LB1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD0RA_0LE0RE_0RF0LF_1RB1RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_18 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LG1RD_0RB1LA_0LF0RF_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RG1LD_0LB1RA_0RF0LF_0RA0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_19 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RD1RA_1LE1LC_1RC0LF_1LG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LD1LA_1RE1RC_1LC0RF_1RG0RB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_20 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1RF_0LC1LE_0RB0LF_1LB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1LF_0RC1RE_0LB0RF_1RB0LG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6989_21 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RD1LC_0RF0LE_0RG0LC_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LD1RC_0LF0RE_0LG0RC_1RA0LE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_22 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RD0LD_1LB0LE_1RF1LE_1RA0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0LD0RD_1RB0RE_1LF1RE_1LA0LA_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_23 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RF_1LE1RF_0LG0LD_0RA---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1LD0LF_1RE1LF_0RG0RD_0LA---_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6989_24 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LC1LD_1RB1LE_0RG1RF_1LB0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RC1RD_1LB1RE_0LG1LF_1RB0LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
