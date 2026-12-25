(* CTL7D_202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1LE1LD_1RB0RB_1RA0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1RE1RD_1LB0LB_1LA0LG_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0LE_0LF0LD_0LG1RA_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1LE0RE_0RF0RD_0RG1LA_1LG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_0LE0RE_0RF0LC_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RC_0RE0LE_0LF0RC_1LB0LG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LD_0LE1LG_1LA1LE_0RB1RB_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RD_0RE1RG_1RA1RE_0LB1LB_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_04 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_0LB1LD_0RB0LC_1RE0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0LD_0RB1RD_0LB0RC_1LE0LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_05 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG1RE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG1LE_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_06 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1LD1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1RD1LG_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RG1LD_0LE0LD_1LA0RA_0RG1RB_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LG1RD_0RE0RD_1RA0LA_0LG1LB_1LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RG1LD_0LE1LG_1LA1LE_0RB1RB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LG1RD_0RE1RG_1RA1RE_0LB1LB_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_09 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1LB_1RD1RE_0RA0LF_1RC0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LD1RB_1LD1LE_0LA0RF_1LC0RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_10 : ~halts (TM_from_str "1RB---_1LC1RG_0RE1LD_1RE0LF_1RF1RC_1LB1LC_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE1RD_1LE0RF_1LF1LC_1RB1RC_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1LD_1RE0LB_1RA0LE_0RE1RF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LF1RD_1LE0RB_1LA0RE_0LE1LF_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE1LD_1RF1LB_1RG1LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE1RD_1LF1RB_1LG1RA_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_0LE0LD_0RF1LC_1RE1LA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_0RE0RD_0LF1RC_1LE1RA_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0LD_1RE0LC_0RF1LD_1RF1RA_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LB0RD_1LE0RC_0LF1RD_1LF1LA_1LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_202_15 : ~halts (TM_from_str "1RB---_1LC1RG_1RB1LD_0RE1RB_1RC0LF_0LE1LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LB1RD_0LE1LB_1LC0RF_0RE1RF_1LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_16 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LB_0RA0LE_1RC0LF_1LG0RD_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RB_0LA0RE_1LC0RF_1RG0LD_1LC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_17 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_1RF0LE_0LF0LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_1LF0RE_0RF0RB_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_18 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD1LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD1RB_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_19 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_1RE0LE_0RF0LA_1LG0RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LF0RD_1LE0RE_0LF0RA_1RG0LG_0RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_20 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RG_0LE0LD_0LF1LC_1RF0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LG_0RE0RD_0RF1RC_1LF0LG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_21 : ~halts (TM_from_str "1RB---_1RC0LA_1LD1RG_1LE0LD_1LF1LE_0LA0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD1LG_1RE0RD_1RF1RE_0RA0LG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_22 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RE_0LG0LE_1LB0RF_1LC1RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0RD0LE_0RG0RE_1RB0LF_1RC1LF_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_23 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RB_0LE1RG_1LF1LA_0LB1LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LB_0RE1LG_1RF1RA_0RB1RE_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_24 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RF_1LE0RB_0LF0LA_1LC1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1LF_1RE0LB_0RF0RA_1RC1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
