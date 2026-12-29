(* CTL7D_6717.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6717) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_00 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LB_1RB1LE_0LF0RG_1RD0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RB_1LB1RE_0RF0LG_1LD0RB_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RD_1RA0RB_0LD0LF_0LG1RC_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LD_1LA0LB_0RD0RF_0RG1LC_0LE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RB0RF_0RE0RB_0LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LB0LF_0LE0LB_0RA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1RE0LB_1RB1LF_0LD0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_1LE0RB_1LB1RF_0RD0LG_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LD_1RB0LF_1LE0RB_1RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RD_1LB0RF_1RE0LB_1LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LD_1RB0RF_1LE0RB_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RD_1LB0LF_1RE0LB_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1RD_1RA0RE_0LC0RB_0LE0LG_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF1LD_1LA0LE_0RC0LB_0RE0RG_0RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_1RE1LG_1RF0LG_0RF0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_1LE1RG_1LF0RG_0LF0LB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RD_0RG0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LD_0LG0RD_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RD_0RG1RD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LD_0LG1LD_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RE1LD_1LE0LD_1LA1LG_0RF0RB_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE1RD_1RE0RD_1RA1RG_0LF0LB_0RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6717_11 : ~halts (TM_from_str "1RB---_1LC1RF_0RF1LD_1RE0LA_0LG0RB_0RE1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF1RD_1LE0RA_0RG0LB_0LE1RG_0RC0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_12 : ~halts (TM_from_str "1RB---_1RC---_1LD0RG_0RC0LE_1RG1LF_0LA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD0LG_0LC0RE_1LG1RF_0RA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RD_1RG1LE_0LG1RF_1LF0LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LD_1LG1RE_0RG1LF_1RF0RE_0LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_14 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE0LB_1RG0LF_1LG0LE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE0RB_1LG0RF_1RG0RE_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_15 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1LF_1LE1RE_0LB1RF_0RC0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1RF_1RE1LE_0RB1LF_0LC0LG_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_16 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RB_1RA1LE_0RC1LF_0LG0LD_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LB_1LA1RE_0LC1RF_0RG0RD_0RB0RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_17 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_0LE1LB_0RB0LF_1RA0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LE_0RE1RB_0LB0RF_1LA0RG_0RA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_18 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RG_0LE0RF_1LB1RE_0RB1RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LG_0RE0LF_1RB1LE_0LB1LA_0LC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_19 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_0LD1LE_0LA0LB_0RF0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_0RD1RE_0RA0RB_0LF0LG_1RD1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_20 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RC_0RD1RE_1LB0LE_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LC_0LD1LE_1RB0RE_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6717_21 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RF_1LE1RB_1RB0LF_0LE0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LF_1RE1LB_1LB0RF_0RE0LG_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6717_22 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RB0LE_1RD1LF_0LG0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LB0RE_1LD1RF_0RG0LB_0LA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_23 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1LC0LG_0RD1LB_0LA0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1RC0RG_0LD1RB_0RA0RF_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6717_24 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0RE0RA_1RF1LG_0LE0RB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0LE0LA_1LF1RG_0RE0LB_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
