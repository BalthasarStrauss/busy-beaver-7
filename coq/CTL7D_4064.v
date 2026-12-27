(* CTL7D_4064.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4064) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LF_1LE0RA_1LF0LF_1RG0LE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RF_1RE0LA_1RF0RF_1LG0RE_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RD1RC_1LB0RC_1LF1LD_0LA0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LD1LC_1RB0LC_1RF1RD_0RA0RG_0RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4064_02 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1RC_1RE1LG_0RF1RA_1LB0RD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LD1LC_1LE1RG_0LF1LA_1RB0LD_0LB0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_03 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB1LC_1LF1RF_0RG0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB1RC_1RF1LF_0LG0LD_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1RE1LB_1RC0RG_0RD1LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1LE1RB_1LC0LG_0LD1RG_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4064_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LC1LD_1LE1RG_0LF1LA_1LA0LC_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RC1RD_1RE1LG_0RF1RA_1RA0RC_0LD0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0LD_1LC1LF_1LD1RE_1RG0LG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LE0RD_1RC1RF_1RD1LE_1LG0RG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4064_07 : ~halts (TM_from_str "1RB---_0LC1LB_1LD0LD_1RE0LF_1LF0RG_1LA0LC_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD0RD_1LE0RF_1RF0LG_1RA0RC_0LE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_08 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LC_0RE0LB_0RF1RE_1RA1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RC_0LE0RB_0LF1LE_1LA1LG_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_09 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LB1LG_0RF0RE_1LD0RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LE0RD_1RB1RG_0LF0LE_1RD0LC_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_10 : ~halts (TM_from_str "1RB---_0LC1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_11 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE0LD_0RF1RE_1RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE0RD_0LF1LE_1LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4064_12 : ~halts (TM_from_str "1RB---_0LC1LE_0RB1LD_1LC0LE_1LF0RG_1LG0LA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_0LB1RD_1RC0RE_1RF0LG_1RG0RA_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_13 : ~halts (TM_from_str "1RB---_0LC1RE_1RD0RD_1RE1LF_1LD1RB_1LC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1LD0LD_1LE1RF_1RD1LB_1RC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LE0RE_1RC0LF_0LB1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RE0LE_1LC0RF_0RB1RG_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_15 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_16 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_0RE1RC_1LF0RG_1LC1LB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_0LE1LC_1RF0LG_1RC1RB_0RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_17 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1LE1RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1RE1LB_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4064_18 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LF_0LE0LC_1RF1LD_1RG0LA_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0RF_0RE0RC_1LF1RD_1LG0RA_0LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_19 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE0LA_1RE1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE0RA_1LE1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_20 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1RE1LB_1LF0LC_1LA0LG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1LE1RB_1RF0RC_1RA0RG_1RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_21 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1RE0RF_1LF1RB_0LB0LE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1LE0LF_1RF1LB_0RB0RE_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_22 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0LF_0LE0RG_1LC1LE_1LD0LA_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1LD0RF_0RE0LG_1RC1RE_1RD0RA_0LC1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_23 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LC_1RE0RA_1LF0LB_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RC_1LE0LA_1RF0RB_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4064_24 : ~halts (TM_from_str "1RB---_0RC1LF_0LD0RB_1RE1LE_1LB0RG_0LG0LD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0RD0LB_1LE1RE_1RB0LG_0RG0RD_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
