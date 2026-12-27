(* CTL7D_3423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LD_1RE0LF_0RF1RA_0LB0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RD_1LE0RF_0LF1LA_0RB0RG_1LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3423_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE1LD_1LB1LG_0RF1RE_0LA0RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE1RD_1RB1RG_0LF1LE_0RA0LF_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3423_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_0RB0LD_1RF0LF_0RB0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE0RD_0LB0RD_1LF0RF_0LB0RG_1RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE1LG_0RA0LF_0RA0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LE1RG_0LA0RF_0LA0RG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RA1LG_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LA1RG_0LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_1RE0LA_1LB1RE_0RG1RB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_1LE0RA_1RB1LE_0LG1LB_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3423_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LG1RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RG1LB_1RD0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LD_0LE0LC_1RF1RA_0LD1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1RD_0RE0RC_1LF1LA_0RD1LG_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1RB_0LB1LB_1LE1RF_1LB0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE1LB_0RB1RB_1RE1LF_1RB0LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_09 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RC_1LA1RG_0LG0LF_0LB1RF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LD1LC_1RA1LG_0RG0RF_0RB1LF_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1LD_1LB0LD_0RA1RE_0LD0RG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE1RD_1RB0RD_0LA1LE_0RD0LG_0RE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_11 : ~halts (TM_from_str "1RB---_1LC1LF_1RF0RD_1LF1RE_1RC1RD_1LG0LB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LF0LD_1RF1LE_1LC1LD_1RG0RB_0RA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_12 : ~halts (TM_from_str "1RB---_1LC1LG_0LC1RD_1RE0LD_0RF0RD_1LA0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RC1LD_1LE0RD_0LF0LD_1RA0LA_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LF1RD_0RE0LE_1RA0RF_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF1LD_0LE0RE_1LA0LF_1LC0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LB1LD_1RF0RG_0RA1LE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1RB1RD_1LF0LG_0LA1RE_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_15 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LB1LC_1RA0RF_1RG0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RB1RC_1LA0LF_1LG0LC_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_16 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_0LE0LC_0LF1LG_1RG1RA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RE0RD_0RE0RC_0RF1RG_1LG1LA_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_17 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1LB0RF_0LE0RD_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1RB0LF_0RE0LD_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_18 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RA0LC_0RF0RF_1RG1RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LA0RC_0LF0LF_1LG1LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_1RB0RE_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_1LB0LE_0LA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_20 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1RE0RC_0RF1LF_0RA0LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1LE0LC_0LF1RF_0LA0RF_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_21 : ~halts (TM_from_str "1RB---_1LC1RG_1RG0LD_0LE1LD_0LF0LE_0RB0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LG0RD_0RE1RD_0RF0RE_0LB0RC_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_22 : ~halts (TM_from_str "1RB---_1RC---_1LD0RC_0LF1LE_1LG0LA_0RB0LD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD0LC_0RF1RE_1RG0RA_0LB0RD_1LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3423_23 : ~halts (TM_from_str "1RB---_1RC---_1RD0RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1LD0LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3423_24 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RB_0LE0LD_0LF0LD_1RF0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD1LB_0RE0RD_0RF0RD_1LF0LG_0LA0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
