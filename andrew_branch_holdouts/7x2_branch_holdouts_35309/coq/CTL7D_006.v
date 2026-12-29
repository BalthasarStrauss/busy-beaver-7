(* CTL7D_006.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB0LD_0LB0LC_0LF0RF_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB0RD_0RB0RC_0RF0LF_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RC_1LE0RC_1LA1LF_1LD1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_09 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LE_1LF0LC_1RD0RG_1RB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RE_1RF0RC_1LD0LG_1LB0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_11 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD1LC_1RE0LB_1LA0RE_1LG1LE_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_12 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD1LC_1RE0LB_1LA0RE_1LG1LE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_006_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RF1LD_1LE0LE_1RB0LG_---0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LF1RD_1RE0RE_1LB0RG_---0LA_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_006_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0LD_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE0RD_1LA---_1LG1RE_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_006_15 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0LE_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE0RE_1LA---_1LG1RE_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_16 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0LG_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE0RG_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_17 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0RC_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE0LC_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_18 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0RG_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE0LG_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_19 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LA_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RA_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_20 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LB_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RB_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_21 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LE_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RE_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_22 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1LF_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1RF_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_23 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1RE_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1LE_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_006_24 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE1RF_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RB_1LE1LF_1LA---_1LG1RE_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
