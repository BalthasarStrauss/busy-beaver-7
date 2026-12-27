(* CTL7D_5144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_00 : ~halts (TM_from_str "1RB---_0LC1LG_0RD1LD_1RE1RF_1RA1RC_1RG0LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_0LD1RD_1LE1LF_1LA1LC_1LG0RB_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_01 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0LD_1LE1LB_1RF0RF_1LC0RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LE0RD_1RE1RB_1LF0LF_1RC0LG_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1LA_0LE0RA_0LG1LF_0LB0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1RA_0RE0LA_0RG1RF_0RB0RD_1RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RB_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_04 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1RE1RA_1LC0RG_0LE1LD_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1LE1LA_1RC0LG_0RE1RD_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1RE0LB_1LF1LD_1RC0LE_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1LE0RB_1RF1RD_1LC0RE_1LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RA_1RE1RB_1LF0LG_1RB0LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LA_1LE1LB_1RF0RG_1LB0RE_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_07 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RD_1LB0LE_0LC1RF_0RG0LA_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LD_1RB0RE_0RC1LF_0LG0RA_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5144_08 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LG_1LE0RF_1LC0LG_1RA1RE_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD0RG_1RE0LF_1RC0RG_1LA1LE_0RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_09 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RG_1LE0RG_1LF1LE_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LG_1RE0LG_1RF1RE_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_10 : ~halts (TM_from_str "1RB---_1LC0LB_0RD1RC_1LE1RF_1LB0RG_1RA0RE_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD1LC_1RE1LF_1RB0LG_1LA0LE_0RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_1RE0LB_1LB0RF_1RD1RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RD_1LE0RB_1RB0LF_1LD1LG_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE0LA_0LC1LB_0RB0RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE0RA_0RC1RB_0LB0LG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_13 : ~halts (TM_from_str "1RB---_1LC0RD_1RC1LD_1LE0RE_1LF1LA_0LG1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LC1RD_1RE0LE_1RF1RA_0RG1LG_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0RD_1LE0RB_0LF0LG_0RA1RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0LD_1RE0LB_0RF0RG_0LA1LG_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_15 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1RC0LC_1LB1RF_1RC1RA_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_1LC0RC_1RB1LF_1LC1LA_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_16 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_0LB0LA_1RB0RF_1RG0RG_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_0RB0RA_1LB0LF_1LG0LG_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_17 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_0LE1RC_1LA0LB_0RG1RB_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_0RE1LC_1RA0RB_0LG1LB_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_18 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0RD_0RE1RD_1LF0RF_1LG0LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RG0LD_0LE1LD_1RF0LF_1RG0RB_0RA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_19 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_0RE1RD_1RC0RG_0LA1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_0LE1LD_1LC0LG_0RA1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_20 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LE1LB_1RF1RB_1RG1RB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RE1RB_1LF1LB_1LG1LB_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5144_21 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_0LD1LE_0LA0LE_0RF1RG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_0RD1RE_0RA0RE_0LF1LG_1RB0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_22 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_1LB0LD_1RB0RG_0LE0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LE_1RB0RD_1LB0LG_0RE0RG_0RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_23 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1RE1RB_1LF0LE_0LA0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1LE1LB_1RF0RE_0RA0RG_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5144_24 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RG_1RE1RF_1RF1LB_1LB1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LG_1LE1LF_1LF1RB_1RB1RE_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
