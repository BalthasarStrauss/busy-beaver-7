(* CTL7D_6796.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6796) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_0RE1LG_1LD1LA_0RF0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_0LE1RG_1RD1RA_0LF0LB_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_1LE0LD_1LA0RG_1LF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_1RE0RD_1RA0LG_1RF0LB_0RG1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_1LE0LE_0RB1LD_1LD1LC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RF0LD_1RE0RE_0LB1RD_1RD1RC_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_03 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0RD_1LD1LE_1LF1RC_0LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0LD_1RD1RE_1RF1LC_0RG0LC_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_04 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0RF1RC_0LF1LC_1RA0LB_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_0LF1LC_0RF1RC_1LA0RB_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_05 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RG_1RE0LA_0LF1RB_1LE1LF_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LG_1LE0RA_0RF1LB_1RE1RF_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_1LC0RE_1RD1RF_1RG1LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_1RC0LE_1LD1LF_1LG1RD_0LA1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RA_1RG0LE_0RF0LF_0LD0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LA_1LG0RE_0LF0RF_0RD0LG_1RF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RB_1LE0LE_1RF0LD_0RF1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LB_1RE0RE_1LF0RD_0LF1LG_1LG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_09 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LG_1LE1RE_0LB1RF_0RC0RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0RG_1RE1LE_0RB1LF_0LC0LG_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RA_1RE1LD_1RB0RF_0LG1RF_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LA_1LE1RD_1LB0LF_0RG1LF_1LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_11 : ~halts (TM_from_str "1RB---_1RC0LD_1LC1LD_1LD0LE_0RF1RE_0LG0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RC1RD_1RD0RE_0LF1LE_0RG0LG_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LA1LD_1LE1LF_0LA0LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1RA1RD_1RE1RF_0RA0RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_13 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LF_1LB0RD_1LG1LC_0LC0RC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RF_1RB0LD_1RG1RC_0RC0LC_1RA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RG_1RE0RD_1LB0LB_0RE1LB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LG_1LE0LD_1RB0RB_0LE1RB_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LF_0LF1RE_1LE0RD_0RC1LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RF_0RF1LE_1RE0LD_0LC1RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_16 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_0LC1LE_1LA1LF_0LG1LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_0RC1RE_1RA1RF_0RG1RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_17 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0LB1LE_1RF1LC_0RA0RB_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0RB1RE_1LF1RC_0LA0LB_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_18 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1RE0LC_1LD1LF_0RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_1LE0RC_1RD1RF_0LB0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_19 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_1LC0LB_0LG1LB_0RD1LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RE_1RC0RB_0RG1RB_0LD1RE_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6796_20 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RB_1LE0RA_1LF1RA_1LB0LE_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LB_1RE0LA_1RF1LA_1RB0RE_0LF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1RF1LE_0LC1LE_1RB0RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1LF1RE_0RC1RE_1LB0LA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_22 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_0RC0RB_0LE1LF_0LA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_0LC0LB_0RE1RF_0RA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6796_23 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LE_1LB0RE_1LC0LB_1RE0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RE_1RB0LE_1RC0RB_1LE0RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6796_24 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1RF0LE_1LF1RA_0LG0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LB_1LF0RE_1RF1LA_0RG0RC_1LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
