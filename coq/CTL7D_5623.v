(* CTL7D_5623.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5623) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_00 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0LD_0RE1LC_0RF1RE_1LA1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0RD_0LE1RC_0LF1LE_1RA1LG_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_01 : ~halts (TM_from_str "1RB---_0LC0LB_0RF0LD_1LE1RG_0LB0LD_0RG0RA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LF0RD_1RE1LG_0RB0RD_0LG0LA_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC1LE_1LF0LD_1RG0LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LC_0LC1RE_1RF0RD_1LG0RF_1LA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_03 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0RD_1RC0RG_0RF0RB_0LB0RA_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RE0LD_1LC0LG_0LF0LB_0RB0LA_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_04 : ~halts (TM_from_str "1RB---_0LC1RD_0RF1LD_0LE0LF_1LC0RF_0RG0RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LF1RD_0RE0RF_1RC0LF_0LG0LA_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5623_05 : ~halts (TM_from_str "1RB---_0RC---_0RD0RA_0LE1RB_1LF1RF_1RE0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_0LD0LA_0RE1LB_1RF1LF_1LE0RG_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_06 : ~halts (TM_from_str "1RB---_0RC0LA_1RD0LB_1LE0RD_1LF1LC_1LG1LC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_1LD0RB_1RE0LD_1RF1RC_1RG1RC_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LF_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_08 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LB_1RE1RA_1LB1RD_1RF1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RB_1LE1LA_1RB1LD_1LF1RG_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LE_0LD1RC_1LF1RA_1LE1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RE_0RD1LC_1RF1LA_1RE1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD0RA_1LE0LA_0RB0RG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD0LA_1RE0RA_0LB0LG_1RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LC0LG_1LF0RB_0LF1RE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RC0RG_1RF0LB_0RF1LE_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_0RD1RB_1LG0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_0LD1LB_1RG0LB_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD---_1LE1RA_0RA0LF_0LF0LE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD---_1RE1LA_0LA0RF_0RF0RE_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_14 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RD_1LE1RG_0LA0LF_0LB0LD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LD_1RE1LG_0RA0RF_0RB0RD_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_15 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RD_0LE0RD_1RB1LF_1LG1LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LD_0RE0LD_1LB1RF_1RG1RC_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_16 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LA_1RF0RC_1LC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0RB0RA_1LF0LC_1RC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5623_17 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1RD1RE_1RF1LC_0RG1RB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0RC_1LD1LE_1LF1RC_0LG1LB_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5623_18 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LC_1RD1RE_1RF1LC_0RG1RC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0RC_1LD1LE_1LF1RC_0LG1LC_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_19 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE0RC_1RC0LG_0RF1RB_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE0LC_1LC0RG_0LF1LB_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_20 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB1LG_0LC0LF_1RG0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE1RD_1LB1RG_0RC0RF_1LG0LA_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LB1RD_1LG0RE_0RB---_0RD0LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RB1LD_1RG0LE_0LB---_0LD0RE_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_22 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_1RE0LG_1LF0RC_0LA0RD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_1LE0RG_1RF0LC_0RA0LD_1RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_23 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1RD_0RF1LE_0LA0LB_0RG1RF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD1LD_0LF1RE_0RA0RB_0LG1LF_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5623_24 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0LD_0RB1LE_0RF0LF_1RG0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0LE0RD_0LB1RE_0LF0RF_1LG0RC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
