(* CTL7D_6083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6083) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LB1LA_0LG0RE_1RB1RF_1LC0RF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RB1RA_0RG0LE_1LB1LF_1RC0LF_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_01 : ~halts (TM_from_str "1RB---_0LC1RA_1RD1LD_0LB1LE_0RF0LD_1RG0RF_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_1LD1RD_0RB1RE_0LF0RD_1LG0LF_0RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_02 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_0LE0RC_1LC0LD_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LF0RD_0RE0LC_1RC0RD_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_03 : ~halts (TM_from_str "1RB---_0LC1RG_0RA0LD_1LE0LE_1RC1LF_0RF0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0LA0RD_1RE0RE_1LC1RF_0LF0LG_1LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6083_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RF_0LG1LE_0RF1LF_0RD0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LF_0RG1RE_0LF1RF_0LD0LG_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_05 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1LE1RD_1LA1LC_1RB1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1RE1LD_1RA1RC_1LB1RG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_06 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LB_1LE1LC_1RF0LD_1RA1RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RB_1RE1RC_1LF0RD_1LA1LG_0LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_0LD1RA_1LF0RB_1LG1LC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LB_0RD1LA_1RF0LB_1RG1RC_0RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RG_0LD0LE_0LF1RA_1LA0RB_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LG_0RD0RE_0RF1LA_1RA0LB_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6083_09 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RA_0LB0LC_1RF0LG_1LE1RE_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LA_0RB0RC_1LF0RG_1RE1LE_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC1LC_1LE1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RB0LD_0LE1LD_1RC1RC_1RE1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_11 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_0RE0RG_1LF0LC_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_0LE0LG_1RF0RC_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_12 : ~halts (TM_from_str "1RB---_1LB1LC_1LA1RD_0RF0RE_0LF0RD_1LG0RB_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RA1LD_0LF0LE_0RF0LD_1RG0LB_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_13 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_0LE0RC_1RC0LG_1LE0RF_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_0RE0LC_1LC0RG_1RE0LF_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_14 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_0RE1LG_1RA1RF_1RD0RB_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE1RD_0LE1RG_1LA1LF_1LD0LB_0RB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LB0LD_0LF0RF_0RF1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1RD_1RB0RD_0RF0LF_0LF1LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_16 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LD_0RD1RE_1LA0RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RD_0LD1LE_1RA0LG_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_17 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1LD_0RE1LE_1RG0LF_1RC0LD_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LG1RD_0LE1RE_1LG0RF_1LC0RD_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LC1LD_0RD1RB_0RF0RB_1RA0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC1RD_0LD1LB_0LF0LB_1LA0RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LE1LF_1RB1RE_0LB0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RE1RF_1LB1LE_0RB0RG_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0RE1RD_1LF1RA_0RG0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0LE1LD_1RF1LA_0LG0RE_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_21 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0LF0RF_0RA0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0RF0LF_0LA0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_22 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_1LE0LD_1RC0RF_1LB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_1RE0RD_1LC0LF_1RB0LG_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_23 : ~halts (TM_from_str "1RB---_1LC1RA_1LD1RC_1LE0LE_1RB1LF_0RG0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RD1LC_1RE0RE_1LB1RF_0LG0RD_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6083_24 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LA_1LE0RD_1LF0RB_0LE1LB_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RA_1RE0LD_1RF0LB_0RE1RB_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
