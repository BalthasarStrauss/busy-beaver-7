(* CTL7D_4670.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4670) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4670_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RF1LD_1LA0RG_0RG0LB_1LE1LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LF1RD_1RA0LG_0LG0RB_1RE1RC_1LF1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4670_01 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_1LB0LB_0RF1RG_0RA0RB_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE1RD_1RB0RB_0LF1LG_0LA0LB_0LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_02 : ~halts (TM_from_str "1RB---_0LC1LF_0RD1LB_0RE0RG_1LC1RE_1LE0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_0LD1RB_0LE0LG_1RC1LE_1RE0RC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_03 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RE_1LB0RE_1RF1RD_1LD0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LE_1RB0LE_1LF1LD_1RD0LG_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_04 : ~halts (TM_from_str "1RB---_1LB0LC_1RC1RD_0RE1RA_0RB0LF_1LE0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LC1LD_0LE1LA_0LB0RF_1RE0RG_1LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_05 : ~halts (TM_from_str "1RB---_1LB1RC_1LC0RD_0RE0RG_0RF1RF_1LA1RE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RC0LD_0LE0LG_0LF1LF_1RA1LE_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_1LA0LD_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0LD_1RA0RD_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_07 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RD0RE_1LB0RG_1RD0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD0RB_1LD0LE_1RB0LG_1LD0RC_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_08 : ~halts (TM_from_str "1RB---_1LC0LF_0LD0LB_1RD0RE_1LB0RG_1RD0LC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD0RB_1LD0LE_1RB0LG_1LD0RC_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_09 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC0LE_1RF1RG_1RG0RA_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC0RE_1LF1LG_1LG0LA_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_10 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC1LE_1RF1RB_1RG1RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC1RE_1LF1LB_1LG1LF_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_11 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC1LE_1RF1RB_1RG1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC1RE_1LF1LB_1LG1LF_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4670_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LB1LD_1LE0RF_1RB1LA_1LB0RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RB1RD_1RE0LF_1LB1RA_1RB0LG_1LF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1LD_1LA1RF_1RG0RF_1LG0RB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG1RD_1RA1LF_1LG0LF_1RG0LB_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4670_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RC1LB_1LE0LB_1RF0RF_1RG1RF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LC1RB_1RE0RB_1LF0LF_1LG1LF_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_15 : ~halts (TM_from_str "1RB---_1LC1RD_1LA0RD_1RA0RE_1LF1RE_1LG0LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA0LD_1LA0LE_1RF1LE_1RG0RD_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_16 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_17 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1LE_0RF0LE_1LG1LC_0RA1RG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1RE_0LF0RE_1RG1RC_0LA1LG_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_18 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RF_1LE0RC_1RB0LF_1LB1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LF_1RE0LC_1LB0RF_1RB1RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_19 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RG_1LE1LD_0RF0LD_0RA0RB_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LG_1RE1RD_0LF0RD_0LA0LB_1LF0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_20 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RD0LC_1RA1LE_0RF1LB_---1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LD0RC_1LA1RE_0LF1RB_---1LG_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_21 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1RE1LD_0RF1RE_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1LE1RD_0LF1LE_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_22 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_1LE1LF_1RB---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0LA1RD_1RE1RF_1LB---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_23 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RE1RD_---1LA_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1LE1LD_---1RA_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4670_24 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LE_1LG0RC_0RF1LA_0RD1RF_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RE_1RG0LC_0LF1RA_0LD1LF_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
