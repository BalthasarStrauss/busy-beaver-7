(* CTL7D_748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_00 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA1LE_0LA0LD_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA1RE_0RA0RD_1LG0RA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_01 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA1LE_0LA0LD_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA1RE_0RA0RD_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_02 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD---_1LE1LD_1RA0RG_0RG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD---_1RE1RD_1LA0LG_0LG1LG_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_03 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD1LG_1LF1RE_1LF---_1RA0LC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD1RG_1RF1LE_1RF---_1LA0RC_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_04 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LB1LF_0RG0LE_1LC1RA_0LD0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RB1RF_0LG0RE_1RC1LA_0RD0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_05 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LC_1RE0LC_1RA0RA_0RE0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RC_1LE0RC_1LA0LA_0LE0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_06 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LC_1RE1LC_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RC_1LE1RC_0LA1LE_---1LG_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_07 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0RA_1RA1LE_0LF0LB_1LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0LA_1LA1RE_0RF0RB_1RB0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_08 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD1LA_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD1RA_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_09 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1LC_1RA1LE_0LC1LD_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD1RC_1LA1RE_0RC1RD_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_10 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1LD_1LE1LD_1RA0LC_0RG1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD1RD_1RE1RD_1LA0RC_0LG1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_11 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1LG_1LF1RE_1LF---_1RA0LC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD1RG_1RF1LE_1RF---_1LA0RC_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_12 : ~halts (TM_from_str "1RB0RF_1RC0RE_0LD1RC_1LE1LD_1RA0LC_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0RD1LC_1RE1RD_1LA0RC_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_13 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0RA_1LA1RG_1LE0LF_1LB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD0LA_1RA1LG_1RE0RF_1RB1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_14 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_15 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD1LC_1LB1LE_1RA---_1LG0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD1RC_1RB1RE_1LA---_1RG0RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_16 : ~halts (TM_from_str "1RB0RF_1RC0RE_0RD1LE_0LE0RG_1LF0LD_1RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_0LD1RE_0RE0LG_1RF0RD_1LA0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_17 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_1RG1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_1LG1RB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_18 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RA_1LE1LD_0LA0LD_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LA_1RE1RD_0RA0RD_0LG1LE_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_748_19 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD1LC_1RA1LE_1RG0LC_1LE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD1RC_1LA1RE_1LG0RC_1RE0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_20 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0RA_1LE0LD_1RC0LD_1RG---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD0LA_1RE0RD_1LC0RD_1LG---_0LD0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_748_21 : ~halts (TM_from_str "1RB0RF_1RC0RF_1LD0RE_1LB0LD_1RD1RG_1RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1RD0LE_1RB0RD_1LD1LG_1LA0RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_22 : ~halts (TM_from_str "1RB0RF_1RC0RF_1RD---_1RE0LF_1RF0RA_1LD0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1LD---_1LE0RF_1LF0LA_1RD0RG_1RF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_23 : ~halts (TM_from_str "1RB0RF_1RC0RF_1RD0LG_0LE1LD_1RA0LD_0RE1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_1LD0RG_0RE1RD_1LA0RD_0LE1LF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_748_24 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD---_1LF0LE_0LA1LD_1RA1RE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD---_1RF0RE_0RA1RD_1LA1LE_0LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
