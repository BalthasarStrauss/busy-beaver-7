(* CTL7D_3727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LB_1RE0RA_1LC0RF_0LD0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RB_1LE0LA_1RC0LF_0RD0LG_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LD_0RE0LF_1LB1RA_0LG1LB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LD1RD_0LE0RF_1RB1LA_0RG1RB_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_02 : ~halts (TM_from_str "1RB---_0LC0RC_0RE1LD_1RB0LG_1RF1LD_0LD1LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LE1RD_1LB0RG_1LF1RD_0RD1RF_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3727_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LC_1RF1LB_0RF0RD_1LA1RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LD1RC_1LF1RB_0LF0LD_1RA1LG_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0LE0LD_1RC1LE_0RB0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0RE0RD_1LC1RE_0LB0LG_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_05 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3727_07 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1RD_1RE1RG_1LB0LG_1LE0RE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1LD_1LE1LG_1RB0RG_1RE0LE_1RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_08 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1LE0LA_0LF0LD_1RB1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1RE0RA_0RF0RD_1LB1RD_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_09 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LE0LF_1LE0LF_0LA1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RE0RF_1RE0RF_0RA1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_1RE1LF_1RA1RC_1RB1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LD_1LE1RF_1LA1LC_1LB1RG_1RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3727_11 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RE_1LE1RG_1RC0LF_1LE0LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LE_1RE1LG_1LC0RF_1RE0RF_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RA_0LE0LA_0LF0LD_1RG0LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LA_0RE0RA_0RF0RD_1LG0RG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_13 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RF_1LE0RG_0LG1RF_0RD0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0LF_1RE0LG_0RG1LF_0LD0RF_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LG_1LE0LE_1RG0LF_1RA0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RG_1RE0RE_1LG0RF_1LA0RD_1LG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_15 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1RA_0LE1LB_1LF0LE_1RG0LF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1LA_0RE1RB_1RF0RE_1LG0RF_1RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RD_1LE0LD_1LA0LC_1RB1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LD_1RE0RD_1RA0RC_1LB1LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3727_17 : ~halts (TM_from_str "1RB---_0RC0RG_1LC1RD_1RF0LE_1LB0LD_1RB0RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC1LD_1LF0RE_1RB0RD_1LB0LF_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_18 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RD_1RE0LG_1LF0RD_1RA1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD0LD_1LE0RG_1RF0LD_1LA1RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3727_19 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LE_0RE0LF_1LB0RG_0LG0LA_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RE_0LE0RF_1RB0LG_0RG0RA_0RB1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_20 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LF_1LE0RG_0LA0LD_1RB0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RF_1RE0LG_0RA0RD_1LB0RA_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_21 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1RB0LF_1LF1RG_1RD1LD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1LB0RF_1RF1LG_1LD1RD_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_22 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LF_0RC1LC_1RG0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RF_0LC1RC_1LG0RD_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3727_23 : ~halts (TM_from_str "1RB---_1LC0LA_1LC0LD_1RE0LF_0RF0RD_1LG0RE_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1RC0RD_1LE0RF_0LF0LD_1RG0LE_0RB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3727_24 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE0RC_1LB1LD_0RB0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE0LC_1RB1RD_0LB0LG_1LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
