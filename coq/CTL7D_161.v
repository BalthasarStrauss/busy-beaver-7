(* CTL7D_161.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 161) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_00 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0LG_1LE1RA_0LF---_1LC0RF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_0LD0RG_1RE1LA_0RF---_1RC0LF_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RB0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RB0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_0LF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_0RF0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_0RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_0LC0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_0RC0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_0LC0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_1LA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_1RA0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_1LE1RA_1LB---_1LC0LE_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD0RF_1RE1LA_1RB---_1RC0RE_1RC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_10 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0LB_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0RB_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_11 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_12 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD0LB_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD0RB_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_13 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1LD_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1RD_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_14 : ~halts (TM_from_str "1RB1RE_0RC1LC_1RD0RD_0RE0LG_1RF1RA_1LD---_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RC_1LD0LD_0LE0RG_1LF1LA_1RD---_0RB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_15 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RB_0LE0LD_1RG0LF_1LD0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LB_0RE0RD_1LG0RF_1RD0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_161_16 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0RC_0RE---_1RF0RF_1LG0LC_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA0LC_0LE---_1LF0LF_1RG0RC_0RG0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_17 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LG_1RA0RE_1LF0LG_---1LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD1RG_1LA0LE_1RF0RG_---1RB_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_18 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD0LD_1LA1LD_1RC0LE_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD0RD_1RA1RD_1LC0RE_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_19 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD---_1LE0LA_0RF0LE_1LC0RA_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_0RD---_1RE0RA_0LF0RE_1RC0LA_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_20 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LD_1LC0LE_1LB0RF_1RA---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RD_1RC0RE_1RB0LF_1LA---_0RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_21 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD1LA_0LE0RA_1LC1LF_1LC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD1RA_0RE0LA_1RC1RF_1RC0RF_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_161_22 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RF1LD_1RG1LA_0LC0LE_1RD---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_0LF1RD_1LG1RA_0RC0RE_1LD---_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_23 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1LD_1RA0LG_1LB1RF_1RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RF1RD_1LA0RG_1RB1LF_1LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_161_24 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1LE1LC_1RF0LC_0LC0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1RD_1RE1RC_1LF0RC_0RC0LA_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
