(* CTL7D_4935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_00 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD0LA_0RE0LB_---1RF_1RC1RD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD0RA_0LE0RB_---1LF_1LC1LD_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_01 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1LE0LB_1RF1LG_1RA0RE_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---0RD_1RE0RB_1LF1RG_1LA0LE_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_02 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD1LB_0RF1RE_---0RF_1LC1RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD1RB_0LF1LE_---0LF_1RC1LF_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LB1RF_1RE---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RB1LF_1LE---_1LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0RA_---0RF_1RC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0LA_---0LF_1LC0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LC0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1RD_0LB1RC_1RG0LF_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE1LD_0RB1LC_1LG0RF_0RA1RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1RE0LG_1RE0LF_1RA1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1LE0RG_1LE0RF_1LA1LB_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LA_0RF1RD_1RB1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0RC_1LE0RA_0LF1LD_1LB1RF_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4935_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_0RE1LE_---1LA_1RG1RF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD1RB_0LE1RE_---1RA_1LG1LF_1LC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_12 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RG0LD_1LA---_0RA1RF_0RC1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_0LG0RD_1RA---_0LA1LF_0LC1LE_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LB0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RB0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_1LE0RE_0RB0LF_0LE1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_1RE0LE_0LB0RF_0RE1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_15 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0LE0LA_1RF1LE_0RB1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1RD_0RE0RA_1LF1RE_0LB1LF_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_16 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1LD_0LE0LA_1RF1LE_0RB1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_---1RD_0RE0RA_1LF1RE_0LB1LF_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF0LD_1RD1RE_0LE0RB_1RA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF0RD_1LD1LE_0RE0LB_1LA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_18 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF0RD_1LC1RE_0RD1RC_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF0LD_1RC1LE_0LD1LC_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_19 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF0RD_1LC1RE_1LE1RC_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF0LD_1RC1LE_1RE1LC_1RA0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4935_20 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RF1LD_0LE0LA_0RB0LE_---0RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1LF1RD_0RE0RA_0LB0RE_---0LB_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_21 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1RE---_0LF1RF_0RB0RB_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1LE---_0RF1LF_0LB0LB_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4935_22 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA1LD_1RC1RE_0RA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RF0RD_1RA1RD_1LC1LE_0LA0LA_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4935_23 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LF0LD_1LA1LD_1RC1RE_0RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RF0RD_1RA1RD_1LC1LE_0LA0LC_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4935_24 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1RE1RF_0RB1RD_---0LA_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1LE1LF_0LB1LD_---0RA_0LG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
