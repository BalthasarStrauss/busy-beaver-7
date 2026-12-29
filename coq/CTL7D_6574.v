(* CTL7D_6574.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6574) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RF_1LE0RA_1LF1RF_0LG0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LF_1RE0LA_1RF1LF_0RG0LE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_01 : ~halts (TM_from_str "1RB---_0LC0LB_0RA1RD_1RE0LE_0LF0RG_0RB1LF_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LA1LD_1LE0RE_0RF0LG_0LB1RF_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_0RG0RA_0RB0RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_0LG0LA_0LB0LE_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LB0RA_0RB0RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RB0LA_0LB0LG_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RG0LD_0RE0LF_0LF0RD_1LC1RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LG0RD_0LE0RF_0RF0LD_1RC1LD_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RB_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LB_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_0RE0RG_1RF0LF_1LE1LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_0LE0LG_1LF0RF_1RE1RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_07 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LF_1RE1RG_1LC1LD_0LE0LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RF_1LE1LG_1RC1RD_0RE0RC_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6574_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE0LE_1RF0LD_0LG0LC_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_1RE0RE_1LF0RD_0RG0RC_1LE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_09 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_0RG1LE_1RF1RC_0LC0RA_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD0RB_0LG1RE_1LF1LC_0RC0LA_0LE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_10 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_0LE1RE_0RF0RA_1RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_0RE1LE_0LF0LA_1LG0LF_1LD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF1LC_1RC0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF1RC_1LC0LA_0RC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_0LB0RD_1RF0LC_1RG0RA_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RE0RD_0RB0LD_1LF0RC_1LG0LA_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_13 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_0RE1LD_0LF0LE_0RA1RB_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LG_0LE1RD_0RF0RE_0LA1LB_1LF1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_14 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1LC_0RE1RB_0RF1RE_1RG0RB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1RC_0LE1LB_0LF1LE_1LG0LB_0LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_15 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LG_0LE0RG_0RF0LF_1LE1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RG_0RE0LG_0LF0RF_1RE1RB_1RF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_16 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1RF1LB_0LB1RD_0RA1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_1LF1RB_0RB1LD_0LA1LG_1LC0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_17 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RD_1RF0LE_1LD0LB_1RE0RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LD_1LF0RE_1RD0RB_1LE0LG_0LD0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_18 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RD_0LG0LE_1LB0LF_0RG1LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LD_0RG0RE_1RB0RF_0LG1RD_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_19 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RA_1LE1RE_0LF0RG_1RB0LE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LA_1RE1LE_0RF0LG_1LB0RE_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_20 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_---1LF_1LB0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_---1RF_1RB0RF_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_21 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LG_0LE1LE_1LB0LC_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RG_0RE1RE_1RB0RC_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_22 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1LB0RC_1LF0RA_0RG0LD_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_1RB0LC_1RF0LA_0LG0RD_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6574_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE1RE_0LF0RD_1RG0LE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE1LE_0RF0LD_1LG0RE_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6574_24 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LC0LD_0LE1RC_0RF1RA_1RD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RC0RD_0RE1LC_0LF1LA_1LD---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
