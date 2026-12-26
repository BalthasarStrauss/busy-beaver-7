(* CTL7D_2207.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2207) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_00 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RB0LC_1LF0RA_0LC0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_0LB0RC_1RF0LA_0RC0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RB0LC_1LF0RA_0LC0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_0LB0RC_1RF0LA_0RC0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LE_0RB0LC_1LF0RA_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RE_0LB0RC_1RF0LA_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2207_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LF_0RB0LE_0RC0LC_0LD0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RF_0LB0RE_0LC0RC_0RD0RA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2207_04 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LF_0RB0LE_0RC0LC_0LD0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RF_0LB0RE_0LC0RC_0RD0LC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_1RB0LE_1LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_1LB0RE_1RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_06 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1LE_1RB0LC_0LF1LC_0RB0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD1RE_1LB0RC_0RF1RC_0LB0RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_07 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LE_1LC0LC_0RF1LD_1RA---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0RE_1RC0RC_0LF1RD_1LA---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LE_1LE0RF_0LC1LC_1LC1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0RE_1RE0LF_0RC1RC_1RC1LB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_09 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LE_1LE0RF_0LC1LC_1LC1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0RE_1RE0LF_0RC1RC_1RC1LB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RD_0RF0LE_1LF1LD_0RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_0RD0LD_0LF0RE_1RF1RD_0LA1RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LA_0LE0LD_0RF1LC_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0RA_0RE0RD_0LF1RC_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LE_0LE0LD_0RF1LC_1RF0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0RE_0RE0RD_0LF1RC_1LF0RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LF_1RE1RD_1RF0LA_1LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0RF_1LE1LD_1LF0RA_1RC0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0LF_1RE1RD_1RF0RA_1LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0RF_1LE1LD_1LF0LA_1RC0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2207_15 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_1LE0RD_0LE0LF_1LB1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LA_1RE0LD_0RE0RF_1RB1LD_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_16 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RE_0LA0LC_1LC1RF_---0RA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LE_0RA0RC_1RC1LF_---0LA_0RF0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_17 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1LE0LE_1RB1LA_0RD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1RE0RE_1LB1RA_0LD1LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_18 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1RC0LD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_19 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_0RE1LE_1RF0LE_1RA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1RC_0LE1RE_1LF0RE_1LA0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_20 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_1LE0LD_1RF1RE_0LB0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1RC_1RE0RD_1LF1LE_0RB0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_21 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1LC_1LE0LD_1RF1RE_1RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1RC_1RE0RD_1LF1LE_1LC0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_22 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0RA_1LE0LD_1RC1LF_1LA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0LA_1RE0RD_1LC1RF_1RA1RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_23 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD1RG_0LE1LD_1RA0LF_0LE1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD1LG_0RE1RD_1LA0RF_0RE1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2207_24 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RF0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LF0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
