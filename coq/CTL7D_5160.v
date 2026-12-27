(* CTL7D_5160.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5160) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RF0RD_0LE1RA_0LC1LB_1RG0RC_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LF0LD_0RE1LA_0RC1RB_1LG0LC_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_01 : ~halts (TM_from_str "1RB---_0LC0RE_1RA0LD_1LB1LE_1RF0RC_1RG0RB_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA0RD_1RB1RE_1LF0LC_1LG0LB_0LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5160_02 : ~halts (TM_from_str "1RB---_0LC0RE_1RA1LD_1LB1LG_0LF1LF_0RB0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA1RD_1RB1RG_0RF1RF_0LB0RG_0LC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0LC_1RE0RE_1LF0RC_1RG0LG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LD0RC_1LE0LE_1RF0LC_1LG0RG_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LE0RE_1RA1RF_0LF0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RE0LE_1LA1LF_0RF0RG_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LC_1RE0RG_0LE0LF_0LB1LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RC_1LE0LG_0RE0RF_0RB1RF_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5160_06 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_0RE0LF_1LF1LA_0LG0RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_0LE0RF_1RF1RA_0RG0LA_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RA_1RB0LF_1RF1LE_1LD0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LA_1LB0RF_1LF1RE_1RD0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_08 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RG_0LE0LF_0RA1RF_0LC0RC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LG_0RE0RF_0LA1LF_0RC0LC_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_09 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LA_1RE0RE_1LF1RB_1LG0LF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RA_1LE0LE_1RF1LB_1RG0RF_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_10 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LD_1LE0RF_0LF0LC_0RA0LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RD_1RE0LF_0RF0RC_0LA0RF_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RB1LD_1LE0RE_1LF1LA_0LG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LB1RD_1RE0LE_1RF1RA_0RG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_12 : ~halts (TM_from_str "1RB---_1LC0RD_1RB1LD_1LE0RE_1LF1LA_0LG1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LB1RD_1RE0LE_1RF1RA_0RG1LG_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5160_13 : ~halts (TM_from_str "1RB---_1LC0RE_0RE1RD_0RC1RC_1RF1RB_1LG1RF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LE1LD_0LC1LC_1LF1LB_1RG1LF_1RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LD_1LE0RB_0LF0LG_0RA1RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RD_1RE0LB_0RF0RG_0LA1LG_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5160_15 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0RB_0LC0LG_1LG1RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0LB_0RC0RG_1RG1LD_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5160_16 : ~halts (TM_from_str "1RB---_1LC1RB_1RA0LD_1LE0RF_0LC0LG_1RD1RB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LA0RD_1RE0LF_0RC0RG_1LD1LB_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_17 : ~halts (TM_from_str "1RB---_1LC1RE_1LA0LD_0LB1LD_0RF0RE_0RG0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RA0RD_0RB1RD_0LF0LE_0LG0RG_1RG1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_18 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA1RB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA1LB_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_19 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LE1LE_1LB0LA_0RB0RG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_0RE1RE_1RB0RA_0LB0LG_0RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_20 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_0RC1RE_0LB1LF_1RB0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_0LC1LE_0RB1RF_1LB0RG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_21 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1RC_0LE1RB_1LC1LF_1LE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD1LC_0RE1LB_1RC1RF_1RE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5160_22 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RA_1RE1LD_1RF0LC_0RG0LB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LA_1LE1RD_1LF0RC_0LG0RB_1RC0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LF1LD_1RB0RG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RF1RD_1LB0LG_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5160_24 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1RF0LE_1RD1LD_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1LF0RE_1LD1RD_---1RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
