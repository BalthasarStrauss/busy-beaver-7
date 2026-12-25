(* CTL7D_832.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 832) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0LA0RE_1RB1LF_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LE_0RA0LE_1LB1RF_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0LA1LE_1RB1LF_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LE_0RA1RE_1LB1RF_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RE_0LA1RG_1RB1LF_0LE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LE_0RA1LG_1LB1RF_0RE0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RD_0LA0LG_1RB1LF_---0RD_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LD_0RA0RG_1LB1RF_---0LD_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_832_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RF_0LA---_0RB0LG_0RD0LE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LF_0RA---_0LB0RG_0LD0RE_0LB0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RF_0LA1LE_1RB0LF_1LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LF_0RA1RE_1LB0RF_1RG0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RG_0LA0RC_0LF0LE_1RF1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LG_0RA0LC_0RF0RE_1LF1LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RG_0LA1LE_1RB0LF_---0LD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LG_0RA1RE_1LB0RF_---0RD_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RG_0LA1LE_1RB0LF_---1LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LG_0RA1RE_1LB0RF_---1RC_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_09 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_0RE1LG_1LF0LB_1RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_0LE1RG_1RF0RB_1LA1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LC0LA_1RF0RA_0RG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RC0RA_1LF0LA_0LG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_11 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LC0LA_1RF0RA_1RG---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RC0RA_1LF0LA_1LG---_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_12 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LE1LF_0LC0RA_1LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RE1RF_0RC0LA_1RA0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_13 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LE1LF_0LC0RA_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RE1RF_0RC0LA_1LA0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_14 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1LE1LF_0LC0RA_1RG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1RE1RF_0RC0LA_1LG0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_15 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1RE1LF_0LC0RA_1LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1LE1RF_0RC0LA_1RA0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_16 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1RE1LF_0LC0RA_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1LE1RF_0RC0LA_1LA0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_17 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LD_1RE1LF_0LC0RA_1RG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RD_1LE1RF_0RC0LA_1LG0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_832_18 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_0LA0RF_1LC0RA_0LC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_0RA0LF_1RC0LA_0RC0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_19 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_0LF1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_0RF1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_20 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_0LF1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_0RF1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_21 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_1LE1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_1RE1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_22 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_1LE1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_1RE1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_23 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_1RE1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_1LE1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_832_24 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1LE---_0LC0RA_1RE1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1RE---_0RC0LA_1LE1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
