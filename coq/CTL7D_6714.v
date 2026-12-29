(* CTL7D_6714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0RC_1RE0LG_1LD1RF_1RC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_1RD0LC_1LE0RG_1RD1LF_1LC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_01 : ~halts (TM_from_str "1RB---_0LC0RA_0RE0LD_1LC0LB_0LG0RF_1RE0RG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_0LE0RD_1RC0RB_0RG0LF_1LE0LG_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6714_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LF0LD_0RE0RG_1LB0RA_1RD0LG_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RF0RD_0LE0LG_1RB0LA_1LD0RG_0RF0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LG0RD_1LE0RF_1RB1LD_0RA1RC_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RG0LD_1RE0LF_1LB1RD_0LA1LC_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6714_04 : ~halts (TM_from_str "1RB---_0LC1LE_0RD1LC_1RA0LB_0RF1RE_1RG0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0LD1RC_1LA0RB_0LF1LE_1LG0RE_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6714_05 : ~halts (TM_from_str "1RB---_0LC1LE_0RD1LC_1RA0LB_0RF1RE_1RG1RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0LD1RC_1LA0RB_0LF1LE_1LG1LG_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_06 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LB_0RE1RF_1LC0LC_1RA0RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LD1RB_0LE1LF_1RC0RC_1LA0LG_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_07 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0RD_1LE0RB_1LC0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LE0LD_1RE0LB_1RC0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_08 : ~halts (TM_from_str "1RB---_0LC1RE_1LA0LD_1LB1LG_0RF1LC_1RD0LG_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RA0RD_1RB1RG_0LF1RC_1LD0RG_1LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_09 : ~halts (TM_from_str "1RB---_0LC1RE_1LG0RD_0RE0RD_1LF1RD_0LB0LE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RG0LD_0LE0LD_1RF1LD_0RB0RE_1RA1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_10 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RD_0RE0LF_1LC0LG_0LE1RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RD1LD_0LE0RF_1RC0RG_0RE1LF_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_11 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1RD_1RC0LE_1LF0LD_0RB1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1LD_1LC0RE_1RF0RD_0LB1LF_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_12 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RF_1LE0LG_1RF0LD_0RB1RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LF_1RE0RG_1LF0RD_0LB1LG_0RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1LG_1LF0LE_0LA0RB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1RG_1RF0RE_0RA0LB_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_15 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LE_0LD1RC_0RB1LF_1LA1RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RE_0RD1LC_0LB1RF_1RA1LG_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_16 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LF_1LD1LE_0LF1RG_1LA0LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RF_1RD1RE_0RF1LG_1RA0RE_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6714_17 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LA_1RE0RD_1LF0LC_1LG0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RA_1LE0LD_1RF0RC_1RG0RE_1LB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6714_18 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0RD_1LE0LD_0LF0LE_1RA0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RC0LD_1RE0RD_0RF0RE_1LA0RG_1RA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6714_19 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0RD_1LE0LD_0LF0LE_1RA0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RC0LD_1RE0RD_0RF0RE_1LA0RG_1RA1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_20 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_0LE1RB_1LE0LF_1RA0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LD_0RE1LB_1RE0RF_1LA0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_21 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0RE0LE_1LF1LC_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_0LE0RE_1RF1RC_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_22 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RA_0RE0LE_1LF0LF_0LG0LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LA_0LE0RE_1RF0RF_0RG0RC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_23 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RB_0RG0LF_0RC0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LB_0LG0RF_0LC0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6714_24 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LC_0LE0LF_1LF0LC_1RG0RF_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RC_0RE0RF_1RF0RC_1LG0LF_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
