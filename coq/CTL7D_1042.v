(* CTL7D_1042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1042) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_00 : ~halts (TM_from_str "1RB1LA_0RC1LB_1RD1LD_1RE---_1LF1RG_1LA0LF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RB_1LD1RD_1LE---_1RF1LG_1RA0RF_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1042_01 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1LD0LE_1RA0LF_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1RD0RE_1LA0RF_1RG0RA_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_02 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE0LG_1LF0LB_1RA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE0RG_1RF0RB_1LA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_03 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1RA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1LA0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RB_0LE1RB_1LG0LF_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LB_0RE1LB_1RG0RF_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LG_1LB1LF_0LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RG_1RB1RF_0RA0RD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_06 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1RB0LD_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1LB0RD_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD0RE_1LE1LD_0LA1RF_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD0LE_1RE1RD_0RA1LF_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_08 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RD0LB_0RA0RE_0LE0RF_1RC---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LD0RB_0LA0LE_0RE0LF_1LC---_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE1LF_1LF0LG_1LA0LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE1RF_1RF0RG_1RA0RE_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LE_0LC0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RE_0RC0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE1LD_1LE0RB_1RD0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE1RD_1RE0LB_1LD0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA1RE_---1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA1LE_---1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LF_1RF1RC_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RF_1LF1LC_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_15 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RA0RA_0RD1RE_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1LA0LA_0LD1LE_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_16 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0RA0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0LA0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_17 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_1RF0RF_0LF1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_1LF0LF_0RF1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_18 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RC_0RF0RB_1LF1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LC_0LF0LB_1RF1LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_19 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD---_1LE0RE_1RA1RG_0LF0LA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD---_1RE0LE_1LA1LG_0RF0RA_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1042_20 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0RB_1LE0LE_1LB1LF_---0LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0LB_1RE0RE_1RB1RF_---0RA_1LB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_21 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1RB0LE_1LC0LF_0LB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1LB0RE_1RC0RF_0RB0RG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_22 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0LD_1LE1LF_---0LC_0LG1LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0RD_1RE1RF_---0RC_0RG1RA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1042_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RA_---1LE_0LF0RF_1LB1LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LA_---1RE_0RF0LF_1RB1RE_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1042_24 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD---_1RE0LG_0LA0RB_0RG1LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD---_1LE0RG_0RA0LB_0LG1RD_0RB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
