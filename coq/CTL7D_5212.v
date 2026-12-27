(* CTL7D_5212.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_00 : ~halts (TM_from_str "1RB---_1LC1RE_1LE0LD_1RC0LF_0RE1RB_0LA0LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RE0RD_1LC0RF_0LE1LB_0RA0RG_1RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_01 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA0RD_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_02 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RG_1LE1LF_0LB1RD_0LG1LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LG_1RE1RF_0RB1LD_0RG1RB_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RA1LE_0LF1LB_0RB1LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LA1RE_0RF1RB_0LB1RG_0RG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_04 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1RE_1LE1RD_1RB0LF_0LD0LG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1LE_1RE1LD_1LB0RF_0RD0RG_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0RE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0LE_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0RE_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0LE_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB1LD_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB1RD_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB1LD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB1RD_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_1LG0LF_0LB1LD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_1RG0RF_0RB1RD_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_1LG0LF_0LB1LD_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_1RG0RF_0RB1RD_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_11 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RG_1RE1RB_1LF1RE_0LA0LE_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LG_1LE1LB_1RF1LE_0RA0RE_0LC1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LF1LD_1RB0RG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RF1RD_1LB0LG_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LG1LD_1RB0LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RG1RD_1LB0RA_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_1RD1LD_1RB0LG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_1LD1RD_1LB0RG_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RF_0LF0LE_0LG1LD_1RB0LA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LF_0RF0RE_0RG1RD_1LB0RA_0RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_16 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LE_1RE1LA_0LF0LC_1LC1LD_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RE_1LE1RA_0RF0RC_1RC1RD_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_17 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_0LF1LE_1RG0RF_1RA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_0RF1RE_1LG0LF_1LA0RC_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_18 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LC_1RD0RE_0RF1LA_1RG0RB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RC_1LD0LE_0LF1RA_1LG0LB_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_19 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_1LE0LD_0RF0LC_1RC1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_1RE0RD_0LF0RC_1LC1LG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_20 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RE_1LG0RC_1RF0LA_0RC0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LE_1RG0LC_1LF0RA_0LC0RG_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_21 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RE_0LE1LF_1LF0RB_1LG0LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0LD0LE_0RE1RF_1RF0LB_1RG0RD_0RA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_22 : ~halts (TM_from_str "1RB0LA_0LB1LC_1LD0RA_0RE0LA_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB1RC_1RD0LA_0LE0RA_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5212_23 : ~halts (TM_from_str "1RB0LA_0LC---_1LF1RD_1RE1LF_0RC0RF_0LG1RA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RF1LD_1LE1RF_0LC0LF_0RG1LA_0LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5212_24 : ~halts (TM_from_str "1RB0LA_0LC---_1LF1RD_1RE1LG_0RC0RG_0RD0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1RF1LD_1LE1RG_0LC0LG_0LD0RD_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
