(* CTL7D_1487.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1487) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_00 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RE0LD_1RA0LF_0RD0RG_1LC0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LE0RD_1LA0RF_0LD0LG_1RC0RD_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_1LA1LG_0RA---_1RA0LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LF0RD_1RA1RG_0LA---_1LA0RG_1LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1RA0LF_0RD---_0RG0LD_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LG0RD_1LA0RF_0LD---_0LG0RD_0RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1RA0LF_0RD---_1LC0LD_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LG0RD_1LA0RF_0LD---_1RC0RD_0RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RG0LD_1RA0LF_0RD---_1LC0LD_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LG0RD_1LA0RF_0LD---_1RC0RD_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_---1LD_1LE0LG_1LA0LG_0RA1RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_---1RD_1RE0RG_1RA0RG_0LA1LF_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_0RE0RG_0LB0RB_---1RD_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RA0RD_0LE0LG_0RB0LB_---1LD_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_0LE1LC_1RF---_0LF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0RB_0RE1RC_1LF---_0RF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_0LC0LA_0RF0LC_0LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_0RC0RA_0LF0RC_0RG1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_09 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_0LC0LA_0RF0RC_0LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_0RC0RA_0LF0LC_0RG1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LE1LD_1RD0LA_0RF0LC_0LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RE1RD_1LD0RA_0LF0RC_0RG1LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_11 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LG1LD_0RE0LA_1RF0LE_1RB0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RG1RD_0LE0RA_1LF0RE_1LB0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_12 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RA0LD_1LE1LG_1RB0LF_0RB0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LA0RD_1RE1RG_1LB0RF_0LB0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_13 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0LG0LE_---1LA_0RA0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0RG0RE_---1RA_0LA0RD_0RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1487_14 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0LG0LE_---1LA_0RA0LD_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0RG0RE_---1RA_0LA0RD_1LG1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_15 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_0LE---_1LA1LE_1RA0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_0RE---_1RA1RE_1LA0LG_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_16 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_1LE---_1LA1LE_1RA0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_1RE---_1RA1RE_1LA0LG_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_17 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1487_18 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0RD_1LG0LE_1LA0RA_0RC---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0LD_1RG0RE_1RA0LA_0LC---_0RG0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1487_19 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0RD_1LG0LE_1LA0RE_0RC---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0LD_1RG0RE_1RA0LE_0LC---_0RG0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_20 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD1RA_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD1LA_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_21 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_22 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE1LD_1LC0LF_0RA0RB_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE1RD_1RC0RF_0LA0LB_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_23 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_0RE1LD_0LF0LB_1RF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_0LE1RD_0RF0RB_1LF0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1487_24 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1RC0LE_1RF0RG_1RE1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1LC0RE_1LF0LG_1LE1LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
