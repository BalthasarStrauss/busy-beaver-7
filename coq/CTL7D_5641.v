(* CTL7D_5641.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5641) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RE_1LE1RB_1RF0LC_0RG1RF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0RC_0RD0LE_1RE1LB_1LF0RC_0LG1LF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_0LC0RE_1RF0LD_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0RD_0RC0LE_1LF0RD_0LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_02 : ~halts (TM_from_str "1RB---_0LC0LE_0LD0RD_1LE1RD_1RF1LG_0RC1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0RD0LD_1RE1LD_1LF1RG_0LC1RC_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1LD_0LE0LF_0RA1RG_0RB1LB_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LG1RD_0RE0RF_0LA1LG_0LB1RB_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0RG0RA_0LD1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0LG0LA_0RD1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_05 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0LD_0LC0RE_1RF0LD_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RE0RD_0RC0LE_1LF0RD_0LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5641_06 : ~halts (TM_from_str "1RB---_0RC---_0RD0RA_0LE1RB_1LF1RF_1RE0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_0LD0LA_0RE1LB_1RF1LF_1LE0RG_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5641_07 : ~halts (TM_from_str "1RB---_0RC0LA_1LD0RG_1LE0LB_1RC1LF_0LG0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1RD0LG_1RE0RB_1LC1RF_0RG0RD_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_08 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE0LF_1LF1RB_1RE1LB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RE0RF_1RF1LB_1LE1RB_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_09 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LB_1RE0RD_1LF1LE_0LC0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RB_1LE0LD_1RF1RE_0RC0RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_10 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LA_1LE1LF_1RB0LF_1LG0RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RA_1RE1RF_1LB0RF_1RG0LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_11 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0RE0RG_1LF0RC_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD0LB_0LE0LG_1RF0LC_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_12 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1LA_0RE1LG_1LF0RG_0LF0RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD1RA_0LE1RG_1RF0LG_0RF0LA_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD0RA_1LE0LA_0RB0RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD0LA_1RE0RA_0LB0LG_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD---_1LE0LF_1LE0RB_1LG0RE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD---_1RE0RF_1RE0LB_1RG0LE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_15 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0LB_0RE1RC_1LF1LE_0LG0RC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0RB_0LE1LC_1RF1RE_0RG0LC_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_16 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1LG_1LE1RG_0RF0LB_0LA0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1RG_1RE1LG_0LF0RB_0RA0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5641_17 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RA_1LE1RF_1RD0LF_1RE0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LA_1RE1LF_1LD0RF_1LE0LA_0RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_18 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RG_0LD0LE_0LF1RA_1RF0RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LG_0RD0RE_0RF1LA_1LF0LB_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_19 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0RF0RE_1LA1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0LF0LE_1RA1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5641_20 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1RD1RE_1RF1LC_0RG0LG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0RC_1LD1LE_1LF1RC_0LG0RG_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_21 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE1LG_0LC0LF_0RA0LC_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1RA_1RE1RG_0RC0RF_0LA0RC_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_22 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_0RA1LE_1LF1LA_0LC1LG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0RD_0LA1RE_1RF1RA_0RC1RG_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_23 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_0RE1LE_1RF1LA_0LC0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF1RD_0LE1RE_1LF1RA_0RC0RG_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5641_24 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1LD_0LE0LD_0RF1RA_1LE0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD1RD_0RE0RD_0LF1LA_1RE0LG_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
