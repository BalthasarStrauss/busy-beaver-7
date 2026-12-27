(* CTL7D_5047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5047) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_00 : ~halts (TM_from_str "1RB---_1LC1LB_1RF1LD_0LE0RF_1LA0LF_1LB1RG_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LF1RD_0RE0LF_1RA0RF_1RB1LG_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_01 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0LC_1RE0LB_1RE0RF_0RG1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD0RC_1LE0RB_1LE0LF_0LG1LE_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF1RE_0RD1RF_0RC1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_0RF1LE_0LD1LF_0LC1RB_0LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LA0LD_1RE0LD_0RF0RG_0RB1RD_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RA0RD_1LE0RD_0LF0LG_0LB1LD_0LC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_04 : ~halts (TM_from_str "1RB---_1LC1RC_1LF0RD_0LB1RE_1RD1RB_1LG0LF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RF0LD_0RB1LE_1LD1LB_1RG0RF_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0RE_0RB1RF_0RB0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG1RD_1RE0LE_0LB1LF_0LB0LD_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5047_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE0LG_0LF1RF_1RE0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LE0RG_0RF1LF_1LE0LA_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5047_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB1RE_1RA0RG_1RD1RF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB1LE_1LA0LG_1LD1LF_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RE_1LA1LF_1RG0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LE_1RA1RF_1LG0RE_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1RE0LC_0LF0RD_0RB1RA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1LE0RC_0RF0LD_0LB1LA_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5047_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0LD_0LE0LF_1RA1LG_0RG0RC_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LB0RD_0RE0RF_1LA1RG_0LG0LC_0LC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5047_11 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LG_1RG0LE_1RD0LF_1RG0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0RG_1LG0RE_1LD0RF_1LG0LA_1RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_12 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LC_1RE0RG_1LF1RC_0RA1LB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RC_1LE0LG_1RF1LC_0LA1RB_0RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5047_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LE1LB_1RF1RB_1RG1RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RE1RB_1LF1LB_1LG1LB_0RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_14 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB1RG_1LB0LE_1RD0RD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LF_1RB1LG_1RB0RE_1LD0LD_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_15 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_1LB0RG_0LE1LF_0LA0LF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_1RB0LG_0RE1RF_0RA0RF_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_0LD0RE_1LG1RF_1RD0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_0RD0LE_1RG1LF_1LD0LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_17 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0RG_0RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_1RG1RC_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_1LG1LC_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5047_19 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RG_1RE1RB_1LF1RE_0LA0LE_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LG_1LE1LB_1RF1LE_0RA0RE_0LC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_20 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RG_1LD0LE_1LB1LF_0LE1LA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LG_1RD0RE_1RB1RF_0RE1RA_1LC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_21 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RB_1RE0LG_1LF1RA_1LD1RF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LB_1LE0RG_1RF1LA_1RD1LF_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_22 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RB_1RE0LG_1RF1RA_1LD1RF_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LB_1LE0RG_1LF1LA_1RD1LF_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5047_23 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RF_1LE1RB_1RA1LC_1LG0LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LF_1RE1LB_1LA1RC_1RG0RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5047_24 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_0RE1RB_1LE1RB_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LA_0LE1LB_1RE1LB_1LD0RG_1RF0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
