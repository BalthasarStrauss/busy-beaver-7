(* CTL7D_881.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 881) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_881_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1LG_1LE0RA_1LF0LF_1LC0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1RG_1RE0LA_1RF0RF_1RC0RB_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_881_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_0RG0RE_1RD0RF_0LF0LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA---_0LG0LE_1LD0LF_0RF0RB_1RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RB_1LG0RE_0LF1RA_0LF1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LB_1RG0LE_0RF1LA_0RF1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RD_1RB0LE_0LB0LF_0LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LD_1LB0RE_0RB0RF_0RG1RD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RE_1RE0LD_0LF0RA_0RG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA1LE_1LE0RD_0RF0LA_0LG0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD---_0RG0LE_1RD1LF_0LB0LF_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD---_0LG0RE_1LD1RF_0RB0RF_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_06 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD0RD_1LE0RA_1LG0LF_0LC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD0LD_1RE0LA_1RG0RF_0RC0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_07 : ~halts (TM_from_str "1RB1LA_1RC1RD_1RD0LG_0RE0RG_1LE1LF_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1LD0RG_0LE0LG_1RE1RF_1LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LC_1LE---_0LF0RA_1LG0RD_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RC_1RE---_0RF0LA_1RG0LD_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LD_1LD0LA_1RF0RG_1LE0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RD_1RD0RA_1LF0LG_1RE0LA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_881_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_1LG1RA_0RD0RF_1RE0RG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD---_1RG1LA_0LD0LF_1LE0LG_0RG0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_881_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RD_0RA0LE_0LF1RC_1LA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LD_0LA0RE_0RF1LC_1RA1RG_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RD_0RF0LA_0RC0LG_1RA---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LD_0LF0RA_0LC0RG_1LA---_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RE_---1LA_1RB0LF_0LB0LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LE_---1RA_1LB0RF_0RB0RG_0RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RG_1LE1LD_0RA0LF_0LD0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LG_1RE1RD_0LA0RF_0RD0RB_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_15 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RA_0LF1LE_---0RC_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LA_0RF1RE_---0LC_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_16 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RA_0LF1RE_---0RC_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LA_0RF1LE_---0LC_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_17 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_---1RB_0RF0RD_1LF1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1LC_---1LB_0LF0LD_1RF1RG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_18 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RG_1LA0RA_---1LF_0RA0LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1LD0LG_1RA0LA_---1RF_0LA0RF_0LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_19 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LE_1LE0LB_0LA1RG_---0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0RE_1RE0RB_0RA1LG_---0RG_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_20 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LE_1LE0LB_0LA1RG_---1LE_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0RE_1RE0RB_0RA1LG_---1RE_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_21 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RA_1LB1LE_1RD0LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0LA_1RB1RE_1LD0RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_22 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD1RG_---0RE_0LE1LF_0LA0LD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD1LG_---0LE_0RE1RF_0RA0RD_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_881_23 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RB_0RE---_1RF0RA_1LF0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD0LB_0LE---_1LF0LA_1RF0RG_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_881_24 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_0LB0LE_0RF1LF_1RA0LD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_0RD---_0RB0RE_0LF1RF_1LA0RD_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
