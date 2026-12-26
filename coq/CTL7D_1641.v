(* CTL7D_1641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_00 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD---_1RE0RG_1LF0LA_0LG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD---_1LE0LG_1RF0RA_0RG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD---_1LF1RE_0RF1LE_1LA0LD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD---_1RF1LE_0LF1RE_1RA0RD_1LE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1LE_---1LC_0LF0RB_1LA1RC_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1RE_---1RC_0RF0LB_1RA1LC_1RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RB1LE_---0LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LB1RE_---0RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_04 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0LF_1LE1LD_1RF0LC_---0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0RF_1RE1RD_1LF0RC_---0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1641_05 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RC_1RE0LD_1LF0RA_---0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LC_1LE0RD_1RF0LA_---0RA_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RF_1RA1LE_0LA1LD_1RC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RB0LF_1LA1RE_0RA1RD_1LC1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1641_07 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LE_1LB1LF_0RG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LB_1RE0RE_1RB1RF_0LG---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_08 : ~halts (TM_from_str "1RB0RA_0LB1LC_1RD1LF_0LB0RE_1RA0LG_1LE1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1LD1RF_0RB0LE_1LA0RG_1RE1RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1RE0RE_1RA1LF_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1LE0LE_1LA1RF_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_10 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1RE0RE_1RA1LF_1LG1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1LE0LE_1LA1RF_1RG1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_11 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LE_1RC1LG_1RA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RE_1LC1RG_1LA1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_0LE0RG_1RF---_1LF1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_0RE0LG_1LF---_1RF1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_13 : ~halts (TM_from_str "1RB0RA_0LC0LE_1RC1LD_1RE0RA_---1LF_1LF1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1LC1RD_1LE0LA_---1RF_1RF1RG_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG1LD_1LE1LF_1RD---_1LF1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG1RD_1RE1RF_1LD---_1RF1RB_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1641_15 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1LD_1LE---_0LC0LG_1RA0LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA1RD_1RE---_0RC0RG_1LA0RD_1RE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_16 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD1LG_1LE---_1LE0LF_1RA0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_0LD1RG_1RE---_1RE0RF_1LA0RG_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_17 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0RE_1RE1LF_0LA1LE_---0LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0LE_1LE1RF_0RA1RE_---0RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_18 : ~halts (TM_from_str "1RB0RA_0RC1RB_1RD1RG_1LE1LE_0LF0LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1LD1LG_1RE1RE_0RF0RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_19 : ~halts (TM_from_str "1RB0RA_0RC1RE_0LD1RA_1LB1LF_0LF1LE_0LB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LE_0RD1LA_1RB1RF_0RF1RE_0RB0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB1RA_1RD---_0RC1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1RE1RD_0RB1LA_1LD---_0LC1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RE0RC_0RA---_1LG1LB_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LE0LC_0LA---_1RG1RB_0LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE1LB_0LC1LG_1LA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE1RB_0RC1RG_1RA1RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_23 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA1LD_1LE---_0LB0LF_0RG0LB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA1RD_1RE---_0RB0RF_0LG0RB_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1641_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE0LD_1LC---_1LF1LG_0LG0LC_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE0RD_1RC---_1RF1RG_0RG0RC_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
