(* CTL7D_6623.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6623) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_00 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB0LG_1RF---_1LB1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB0RG_1LF---_1RB1LG_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_01 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA1RE_---0RF_0LD0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD1RB_1LA1LE_---0LF_0RD0LG_1LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE1RD_0LF0RC_0LF0RG_1RA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE1LD_0RF0LC_0RF0LG_1LA0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LA1LD_0LE0LG_1LF0LG_1RG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RA1RD_0RE0RG_1RF0RG_1LG---_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_04 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_0RA0RG_1LF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_0LA0LG_1RF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_07 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_0RE1LG_0LC1RF_1RD0LC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_0LE1RG_0RC1LF_1LD0RC_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_08 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LA_0LE0RF_0LC1LE_0RG1LC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RA_0RE0LF_0RC1RE_0LG1RC_0LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB0LD_1LB1LG_1LF0RF_1RA0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LB0RD_1RB1RG_1RF0LF_1LA0LC_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_10 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LD_1RA1LG_1RE0RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RD_1LA1RG_1LE0LE_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_11 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LD0RC_1RE1LF_1RC0LD_1RA1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RC_1RD0LC_1LE1RF_1LC0RD_1LA1RB_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_12 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1LD_0LB0LE_1LD1RF_0RA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1RD_0RB0RE_1RD1LF_0LA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LE1LD_1LC0LC_1RF1LA_1RA1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_0RE1RD_1RC0RC_1LF1RA_1LA1LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_14 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RA1RD_0LE---_0LC1LE_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LA1LD_0RE---_0RC1RE_0LG1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_15 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA0LD_0LC0LE_0LF0RE_1LD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA0RD_0RC0RE_0RF0LE_1RD1LC_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_16 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RA_---1RE_1LF0LF_0LG1LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LA_---1LE_1RF0RF_0RG1RE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6623_17 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD1LC_0RE0RG_1LF---_0LA0LE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD1RC_0LE0LG_1RF---_0RA0RE_0LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_18 : ~halts (TM_from_str "1RB1LA_0RC1LC_1LD0RE_0LA0LF_1RC1RE_0LG0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1RD0LE_0RA0RF_1LC1LE_0RG0RD_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_19 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_0LA0LG_1LD0RF_1RE1RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD---_0RA0RG_1RD0LF_1LE1LF_0LE0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_20 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1LB0RC_1RD0LE_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1RB0LC_1LD0RE_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_21 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_0RE1RD_1RF1RG_0RA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_0LE1LD_1LF1LG_0LA---_1LB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_22 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_1LE1RD_1RG1RF_1RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_1RE1LD_1LG1LF_1LB0LE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6623_23 : ~halts (TM_from_str "1RB1LC_0LA1LF_1LD1RF_1RE0LC_1RF1RC_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1RD1LF_1LE0RC_1LF1LC_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6623_24 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RG_1LE1LG_1RA0LF_0RC0LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LG_1RE1RG_1LA0RF_0LC0RA_1LE0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
