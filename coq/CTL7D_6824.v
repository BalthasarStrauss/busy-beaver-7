(* CTL7D_6824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6824_00 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD0RA_1LE1LD_1RC0LC_0RG0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1RD0LA_1RE1RD_1LC0RC_0LG0LD_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_01 : ~halts (TM_from_str "1RB1RF_1LC---_0RE0RD_1LF1RE_1LF0RA_0LG1LD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE0LD_1RF1LE_1RF0LA_0RG1RD_1LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_02 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE0LD_1RE0LF_1RA0RG_0RB1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE0RD_1LE0RF_1LA0LG_0LB1LB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_03 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0RB0RG_1RA0RG_0RB---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0LB0LG_1LA0LG_0LB---_0LC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LA_1RE0RC_1RA0RG_1LB0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LD1RA_1LE0LC_1LA0LG_1RB0RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LB_0RG1RE_0LA1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RB_0LG1LE_0RA1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB0LD_1LE1LB_0RA0RD_1RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB0RD_1RE1RB_0LA0LD_1LG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LG0LD_1RE---_0RF0LC_0LG0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RG0RD_1LE---_0LF0RC_0RG0LB_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RG0LD_1RE0LG_1RA0RF_1LB---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LG0RD_1LE0RG_1LA0LF_1RB---_0RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LD_0RE0LF_1RA0RA_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RD_0LE0RF_1LA0LA_1RG0RB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_1LB1LB_1RA0LA_0RB1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RE0RD_1RB1RB_1LA0RA_0LB1LG_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_11 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD---_0LE1LD_0RA1LD_0RA1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_0RD---_0RE1RD_0LA1RD_0LA1LG_1LE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_12 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD---_0LE1LD_0RA1LD_0RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD---_0RE1RD_0LA1RD_0LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_13 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RB_0LA1LC_0LG0RF_0RB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LB_0RA1RC_0RG0LF_0LB1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_14 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD0RA_1LE1RB_---1LF_0LE0LB_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD0LA_1RE1LB_---1RF_0RE0RB_1RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_15 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0LG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0RG1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_16 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE1LD_1LC1LB_1RA1RF_---0LG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LE1RD_1RC1RB_1LA1LF_---0RG_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_17 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE1LD_1LC1LB_1RA1RF_---0LG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LE1RD_1RC1RB_1LA1LF_---0RG_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_18 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LA1LD_1LA0LC_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RA1RD_1RA0RC_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_19 : ~halts (TM_from_str "1RB1RG_0LC0LF_1LE1LD_1LB1LF_0RB---_0RG1LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1RE1RD_1RB1RF_0LB---_0LG1RB_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_20 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD1LB_1LE---_0RA0LF_1RA0LB_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LD1RB_1RE---_0LA0RF_1LA0RB_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6824_21 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RF1LD_0LE---_1RF0LB_1RG0LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LB_0LF1RD_0RE---_1LF0RB_1LG0RG_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6824_22 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LF0LD_1RE0RC_0LF0RA_1LD1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_0RF0RD_1LE0LC_0RF0LA_1RD1RF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_23 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF0RD_1LA0RE_0RA1RC_1LD0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1RF0LD_1RA0LE_0LA1LC_1RD0RB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6824_24 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RF1LD_1RD0RE_0RB1LB_1LC---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LF1RD_1LD0LE_0LB1RB_1RC---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
