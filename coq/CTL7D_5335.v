(* CTL7D_5335.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5335) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1LB_0RE1RC_1LD1RF_1RG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0LD1RB_0LE1LC_1RD1LF_1LG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LA_0LE1RG_1RF1LE_1LC0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RA_0RE1LG_1LF1RE_1RC0RD_0LF1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_02 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RC_1LB0LG_1LG1RF_0RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LC_1RB0RG_1RG1LF_0LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_03 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LA_0RE1LD_1RF1LC_1RC1RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RA_0LE1RD_1LF1RC_1LC1LB_1LE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_04 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_1LC0LE_1LD0RF_1RE1RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RD_1RC0RE_1RD0LF_1LE1LG_0LE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_05 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RD_1LE0LF_1RG1LC_1LE1LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LD_1RE0RF_1LG1RC_1RE1RF_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_1LE1RD_0RC0LF_0LB0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_1RE1LD_0LC0RF_0RB0RD_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_07 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_---1RE_1LB0RF_1RE1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD0RB_---1LE_1RB0LF_1LE1LG_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1RD_1RA1RE_1LF0RC_0LB0LF_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LG1LD_1LA1LE_1RF0LC_0RB0RF_0LE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0RD_1LE1RD_0RG0LB_1RC0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LE0LD_1RE1LD_0LG0RB_1LC0RG_0RA0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_10 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LC_1RE1LB_0RF0RC_0LF1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD1RC_1LE1RB_0LF0LC_0RF1LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_0RF0RD_1RG1LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_0LF0LD_1LG1RF_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1RC_1RD1LA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1LC_1LD1RA_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB0LC_1RF1RA_1RG0RD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB0RC_1LF1LA_1LG0LD_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5335_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0RE1LB_1LA1LD_1RB0RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RB_0LE1RB_1RA1RD_1LB0LG_1LE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5335_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LG_1LF0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RG_1RF0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1RB_0RB1RF_0RA0RB_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1LB_0LB1LF_0LA0LB_1RG0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_17 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0RA_0RA1RF_1RG0RC_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0LA_0LA1LF_1LG0LC_0RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_18 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LB_1RD0RE_0LG1RF_0RB1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1RB_1LD0LE_0RG1LF_0LB1RG_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_19 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_0LE0RA_1RE0LD_1RA0RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_0RE0LA_1LE0RD_1LA0LG_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_20 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_0RF0LE_1LE0LC_1LA0RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RC_0LF0RE_1RE0RC_1RA0LE_0LA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_21 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1RC_1LE0RF_1LG0LB_1RC1RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1LC_1RE0LF_1RG0RB_1LC1LB_1RA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_22 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LB_1LE0RG_1RD0LC_1LE1LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RB_1RE0LG_1LD0RC_1RE1RC_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5335_23 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RE_1LE0RE_0RG0LF_1RE0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LE_1RE0LE_0LG0RF_1LE0RE_0RC1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5335_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0RG1LE_0LC1LA_1LD1RB_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_0LG1RE_0RC1RA_1RD1LB_1LF1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
