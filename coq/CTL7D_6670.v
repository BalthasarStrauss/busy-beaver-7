(* CTL7D_6670.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6670) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_00 : ~halts (TM_from_str "1RB---_0RC---_1RD0LD_1LE1RE_0LG0LF_0LD0RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1LD0RD_1RE1LE_0RG0RF_0RD0LA_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_01 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RA_1LE0LE_1RG0LF_1LB1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LA_1RE0RE_1LG0RF_1RB1RE_1LA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_0LE1RF_0LB1LE_1RB0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_0RE1LF_0RB1RE_1LB0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LG_0LG1RF_1LG0RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LC_1LE0RG_0RG1LF_1RG0LA_1LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_1RE0LG_0LG1RF_1LG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LC_1LE0RG_0RG1LF_1RG1LG_1LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RD_0RG0LF_0RC0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LD_0LG0RF_0LC0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6670_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RC_0LE0LF_0LA1RC_0RG0LD_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LC_0RE0RF_0RA1LC_0LG0RD_0LG1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_07 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_1LB1RE_1RD1RF_1LC1RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RG_1RB1LE_1LD1LF_1RC1LA_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_08 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LA_0LB0RB_1LE0LF_0LG1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RA_0RB0LB_1RE0RF_0RG1RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_09 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RB_1LE0RC_1LB0LE_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD1LB_1RE0LC_1RB0RE_0LG0RD_1RC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_1RE0LF_0LF0RG_1LB0LB_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_1LE0RF_0RF0LG_1RB0RB_1RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_1RA0LF_1RB0RG_0RG1LE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_1LA0RF_1LB0LG_0LG1RE_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG0LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG0RC_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RC_1RE0RF_1LB0LD_1RG0LC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LC_1LE0LF_1RB0RD_1LG0RC_0RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_14 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LF_0RC0RE_0LF1RA_1LG1LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RF_0LC0LE_0RF1LA_1RG1RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_1RA0RE_1LG0LF_1LG0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_1LA0LE_1RG0RF_1RG0LD_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_16 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1RE0LD_0RF0RC_0LC1RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1LE0RD_0LF0LC_0RC1LA_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RF1LC_1LB0RA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LF1RC_1RB0LA_1RC1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RF1LC_1LB0RA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LF1RC_1RB0LA_1RF1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_19 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LE_1LC0LC_1RF1LC_1RG1LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RE_1RC0RC_1LF1RC_1LG1RC_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6670_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1LE0RC_1LB0LE_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1RE0LC_1RB0RE_1RC0LA_0LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_21 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RG1LD_0RD1RE_1RA1LE_0RC1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LG1RD_0LD1LE_1LA1RE_0LC1RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_22 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA0LG_1RB0RF_0RC1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA0RG_1LB0LF_0LC1LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_23 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6670_24 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
