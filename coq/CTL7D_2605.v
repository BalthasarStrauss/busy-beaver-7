(* CTL7D_2605.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2605) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_00 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_1RF1LA_1LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_1LF1RA_1RC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_01 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LG_0RF1LC_1LD0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RG_0LF1RC_1RD0LC_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_02 : ~halts (TM_from_str "1RB0RC_1LA---_1RF1LD_0LE1LF_0LC1LE_1RG0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LF1RD_0RE1RF_0RC1RE_1LG0RC_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_03 : ~halts (TM_from_str "1RB0RC_1LA1LD_---0RB_1LB1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RD_---0LB_1RB1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_04 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD0LE_0RA1LA_1LF---_0LC0LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD0RE_0LA1RA_1RF---_0RC0RG_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_05 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA1RD_0RA1LE_0LF0LB_1RG0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA1LD_0LA1RE_0RF0RB_1LG0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2605_06 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RD0LC_1RE1LF_0RF0RB_1LB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LD0RC_1LE1RF_0LF0LB_1RB1LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD1LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD1RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1RC1LG_0LB0RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1LC1RG_0RB0LF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE1LB_0RB0LC_1RC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE1RB_0LB0RC_1LC1LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC0LE_1LF1LB_---0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC0RE_1RF1RB_---0RG_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA1LD_0RE0LC_---0LF_1LC0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA1RD_0LE0RC_---0RF_1RC0LG_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2605_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0RD_1RC0LE_1LD0LE_1LE0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0LD_1LC0RE_1RD0RE_1RE0LA_0LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2605_13 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RF_0LE0LA_0LB0LD_1LF1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1LF_0RE0RA_0RB0RD_1RF1RA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2605_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD1RE_1LB0LD_1RF---_0LB1RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD1LE_1RB0RD_1LF---_0RB1LA_1LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_15 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0LB_1LC1RE_0RF1RF_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1LD0RB_1RC1LE_0LF1LF_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_16 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0RB_1LB1RA_0LD0LF_0LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1LD0LB_1RB1LA_0RD0RF_0RG1LF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_17 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0LF_1LE0RB_1LB1LE_0LG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD0RF_1RE0LB_1RB1RE_0RG1RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_18 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LA1LC_0LE0LA_1LF---_1RG0LD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RA1RC_0RE0RA_1RF---_1LG0RD_0LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_19 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RD1LB_0LE1RB_1LA1RF_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LD1RB_0RE1LB_1RA1LF_1RC0LG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_20 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_1LE1RA_1RF0LG_---0RC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_1RD1LC_1RE1LA_1LF0RG_---0LC_1LE1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_21 : ~halts (TM_from_str "1RB0RD_0RC0LE_1RD1RA_1LB0RG_0LF1LE_1LC1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1LD1LA_1RB0LG_0RF1RE_1RC1RB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_22 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD0RA_0LE0RG_1LB0LB_0LD1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD0LA_0RE0LG_1RB0RB_0RD1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_23 : ~halts (TM_from_str "1RB0RD_1LC---_---0LD_1RE0LE_1RF1LC_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_---0RD_1LE0RE_1LF1RC_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2605_24 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LG1LD_1RA0LE_1RF0LF_1RD1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0RG1RD_1LA0RE_1LF0RF_1LD1RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
