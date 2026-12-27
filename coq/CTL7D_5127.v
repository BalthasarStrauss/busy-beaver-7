(* CTL7D_5127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5127_00 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE1LG_0LF0LG_0RC1RF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_0RE1RG_0RF0RG_0LC1LF_1RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5127_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LB0LF_0RF0LG_1LD1LG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RB0RF_0LF0RG_1RD1RG_0LB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_02 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LC_0RA0LG_1RF1LA_1LC0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RD1RC_0LA0RG_1LF1RA_1RC0LG_1LD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RA0RD_1LB1RE_1RF0LB_0LC1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LA0LD_1RB1LE_1LF0RB_0RC1LG_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RA0RD_1LE1RF_0LC1RG_1RE0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LA0LD_1RE1LF_0RC1LG_1LE0RB_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5127_05 : ~halts (TM_from_str "1RB---_0LC1RE_1LE0RD_1LB0RG_1RF0LG_1RG0RE_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RE0LD_1RB0LG_1LF0RG_1LG0LE_0LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5127_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LF_0RE0LA_1RF1RE_1LC0LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RF_0LE0RA_1LF1LE_1RC0RG_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LD1LE_0LF0LE_1RA1LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LE_0RD1RE_0RF0RE_1LA1RA_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_08 : ~halts (TM_from_str "1RB---_0RC1LB_0LD1LG_1LE0RG_0LF0LC_0RA0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0RD1RG_1RE0LG_0RF0RC_0LA0RC_1LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_09 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB0LG_0LF0RF_0RA1RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB0RG_0RF0LF_0LA1LD_0RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_10 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0LG_1LE0RA_1RF0LC_1RC0RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0RD0RG_1RE0LA_1LF0RC_1LC0LE_1RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5127_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LB_1LE0RB_0LG1LF_0LD1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RB_1RE0LB_0RG1RF_0RD1RD_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5127_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LB1LA_1LE0RB_0LG1LF_0LD1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RB1RA_1RE0LB_0RG1RF_0RD1RD_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_13 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RG_1RE0LD_1LF1LC_0RB0LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LG_1LE0RD_1RF1RC_0LB0RE_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_14 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RG_1RE0LD_1LF1LC_0RB0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LG_1LE0RD_1RF1RC_0LB0RE_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_15 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_1RE0LB_1LB0RF_1RD1RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LF1RD_1LE0RB_1RB0LF_1LD1LG_0RE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_16 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1RD_1RB1LE_1LD0RD_0RC0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LG1LD_1LB1RE_1RD0LD_0LC0RB_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_17 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LD_1LE0RE_1LF1LA_0LG1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RD_1RE0LE_1RF1RA_0RG1LG_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_18 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE1LB_1RA1RB_1RG1LF_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE1RB_1LA1LB_1LG1RF_0LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_1RC0LG_0RE1RF_1LC1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_1LC0RG_0LE1LF_1RC1LE_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_20 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_0LE1RC_1LA0LB_0RG1RB_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_0RE1LC_1RA0RB_0LG1LB_1RE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_21 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1RE1RD_1RF0RC_0LB0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1LE1LD_1LF0LC_0RB0RG_0RB1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5127_22 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1RD_1RE0LD_0RF0RD_1LA0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE1LD_1LE0RD_0LF0LD_1RA0LA_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5127_23 : ~halts (TM_from_str "1RB---_1LC1RC_0LG0RD_0RE1RD_1LF0RF_1LG0LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG0LD_0LE1LD_1RF0LF_1RG0RB_0RA1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5127_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1RF_0RE0RB_0LG0LF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1LF_0LE0LB_0RG0RF_1LA1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
