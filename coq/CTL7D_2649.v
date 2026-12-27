(* CTL7D_2649.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2649) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LG_---0RF_0LC1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RG_---0LF_0RC1RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE1LD_0LC1LG_0LA1RB_1LG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1LE1RD_0RC1RG_0RA1LB_1RG0LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_02 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LA0LD_0RE0RE_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RA0RD_0LE0LE_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LB_1RA1LE_1LD0LF_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LD0RB_1LA1RE_1RD0RF_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2649_04 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD1RE_0LE1LD_1LF0RF_0RG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0LD1LE_0RE1RD_1RF0LF_0LG0RA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2649_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_0RD0RA_1LE1RG_1LA0LE_1LB0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0LD0LA_1RE1LG_1RA0RE_1RB0RD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2649_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LC1RD_1LE0RB_0RG1LF_1RE0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RC1LD_1RE0LB_0LG1RF_1LE0RA_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1RE1RF_0LA0LB_1RA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1LE1LF_0RA0RB_1LA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RE_1LA0LF_0LD0LB_0LG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD1LE_1RA0RF_0RD0RB_0RG0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD---_1RE0LD_1LE1LF_1LA1RD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD---_1LE0RD_1RE1RF_1RA1LD_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD0LA_1LE0LA_1LF0LA_1LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0LD0RA_1RE0RA_1RF0RA_1RB1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_11 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD0RA_1LE---_0LF0LD_0LG0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD0LA_1RE---_0RF0RD_0RG0RC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_12 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1RE0RF_1LA0RD_0RB0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG1RD_1LE0LF_1RA0LD_0LB0RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_13 : ~halts (TM_from_str "1RB1LB_1LC0RC_0RG0LD_1RE1LD_0RF1LC_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_0LG0RD_1LE1RD_0LF1RC_1LA0RF_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RD1RC_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LD1LC_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_15 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2649_16 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LG0LD_1LE---_1LF0LB_0RA1LE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RG0RD_1RE---_1RF0RB_0LA1RE_1LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_17 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LA0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1RA0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_18 : ~halts (TM_from_str "1RB1LB_1LC1LG_---0LD_1LE0LB_1RF1LE_1LA0RE_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---0RD_1RE0RB_1LF1RE_1RA0LE_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_19 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LF_0LE0RB_---0LA_0LD1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RF_0RE0LB_---0RA_0RD1RG_0RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_20 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RF_---0LB_1LB1LG_0RA1RD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LF_---0RB_1RB1RG_0LA1LD_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_21 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD0RA_---0LE_1LB0LF_1LB1LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_1RD0LA_---0RE_1RB0RF_1RB1RG_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_22 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD0RC_1LE1LB_1RF0LA_1RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD0LC_1RE1RB_1LF0RA_1LB1LG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_23 : ~halts (TM_from_str "1RB1LB_1RC1RG_1RD---_1LE1LD_0LF0LE_1RF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1LD---_1RE1RD_0RF0RE_1LF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2649_24 : ~halts (TM_from_str "1RB1LC_0LA0LD_0RB1LA_1LE1RF_1LA1LG_0RC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_0LB1RA_1RE1LF_1RA1RG_0LC1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
