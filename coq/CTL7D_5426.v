(* CTL7D_5426.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_00 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_01 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_02 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_03 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1LE_1RA0RD_0LB1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1RE_1LA0LD_0RB1RE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_04 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD1LE_1RA0RD_0LB1RB_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD1RE_1LA0LD_0RB1LB_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5426_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE1LD_1RA0LG_1RE1LE_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE1RD_1LA0RG_1LE1RE_0LF0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_06 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LA1LD_0RB0LG_1RD1RG_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RA1RD_0LB0RG_1LD1LG_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_07 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD1LC_0RE1LF_0RA1RE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD1RC_0LE1RF_0LA1LE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_08 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1RE0LG_1LA0RC_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1LE0RG_1RA0LC_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5426_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE1LB_1LA0LC_1RG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE1RB_1RA0RC_1LG1RD_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_10 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_1LE0LG_0RB---_0LF1RC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_1RE0RG_0LB---_0RF1LC_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5426_11 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE1RD_---0RB_1RF1LC_0RG1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE1LD_---0LB_1LF1RC_0LG1LA_1RE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LC1LD_1LE1RA_1LC0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_0RC1RD_1RE1LA_1RC0LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_0RA1LB_0RA1RE_---1RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_0LA1RB_0LA1LE_---1LG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_14 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_15 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_0RA1RE_---1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_0LA1LE_---1LG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_16 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LB_1LF1RE_---1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RB_1RF1LE_---1LG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_17 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LC_0RA1RE_---0RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RC_0LA1LE_---0LG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_18 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5426_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LB_---0RE_1RF1RG_1RD0RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RB_---0LE_1LF1LG_1LD0LG_1LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE1LF_0RA1RE_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE1RF_0LA1LE_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_21 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_22 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RG_---1LE_0LF0RG_1LB1LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LG_---1RE_0RF0LG_1RB1RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_23 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RG_---1RE_0LF0RG_1LB1LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB1LG_---1LE_0RF0LG_1RB1RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5426_24 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LB1LB_1LG1LF_1RA0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RB1RB_1RG1RF_1LA0LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
