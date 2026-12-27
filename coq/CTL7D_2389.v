(* CTL7D_2389.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2389) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_00 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_0LA1RF_1RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_0RA1LF_1LG1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_01 : ~halts (TM_from_str "1RB1LD_1RC1LE_0RD0RE_1LE0LF_1RF1LB_0RC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_0LD0LE_1RE0RF_1LF1RB_0LC0RG_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_02 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RF_0LC1LA_---0LF_1RG0LB_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LF_0RC1RA_---0RF_1LG0RB_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_03 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LD0RC_0LF0RB_1LC---_1LB1LG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RD0LC_0RF0LB_1RC---_1RB1RG_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2389_04 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1LF0LC_0LD1RB_1LG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1RF0RC_0RD1LB_1RG0LD_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LD_1LA0LA_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RD1RD_1RA0RA_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_06 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1RD_1LA1RF_1LF0RF_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RG1LD_1RA1LF_1RF0LF_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_07 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LE1LD_1RA1LC_0LD0LC_1RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RE1RD_1LA1RC_0RD0RC_1LG1LB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_08 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1LF_0LA1LA_0RB1LD_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1RF_0RA1RA_0LB1RD_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0LA---_1LF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0RA---_1RF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0LA_1LE1LF_1LA0LD_0LG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0RA_1RE1RF_1RA0RD_0RG0LE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_11 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0RA_1LE0LD_1RC0LF_1LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0LA_1RE0RD_1LC0RF_1RD1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_12 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0LF_1LE1LF_0RD0LD_1LA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0RF_1RE1RF_0LD0RD_1RA0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_0RA0LF_1LF---_0LA1LD_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_0LA0RF_1RF---_0RA1RD_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_14 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RG1LD_---0RA_0LF0RF_1RC0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_1LG1RD_---0LA_0RF0LF_1LC0RC_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_15 : ~halts (TM_from_str "1RB1LE_1LC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_16 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LC_---0LF_0RG0LA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RC_---0RF_0LG0RA_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2389_17 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RD1LD_0RE0LA_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_0LD1RD_0LE0RA_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2389_18 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LB_1LC1RE_0RF1RG_---1RA_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD0RB_1RC1LE_0LF1LG_---1LA_0LA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_19 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LA0RD_1RC1LD_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_1RA0LD_1LC1RD_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_20 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD---_1RA0LA_1LA1RG_1LA0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD---_1LA0RA_1RA1LG_1RA0LG_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_21 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_1LA0RA_1LD1LF_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LB_1RA0LA_1RD1RF_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_22 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2389_23 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1RF_1LA1RD_0LC1RF_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1LF_1RA1LD_0RC1LF_1LG0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2389_24 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LF_0LC0RA_0RC0LF_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RF_0RC0LA_0LC0RF_1RA1RG_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
