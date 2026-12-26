(* CTL7D_2301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD1RC_1LE1RB_0LA1LA_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LD1LC_1RE1LB_0RA1RA_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LC_---0LE_1LB1LA_1RG1RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1LD1RC_---0RE_1RB1RA_1LG1LC_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2301_02 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2301_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD1LB_0RF0RE_1LG0LC_1RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LD1RB_0LF0LE_1RG0RC_1LA1LD_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2301_04 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RB_0LA0RB_0LG0LF_1RE0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LB_0RA0LB_0RG0RF_1LE0RG_1RC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD---_1LA0LE_1RG0RF_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD---_1RA0RE_1LG0LF_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_06 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RG_1RG1LE_0RB0LB_0LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LG_1LG1RE_0LB0RB_0RD---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_07 : ~halts (TM_from_str "1RB1LE_1RC0RA_0RD1RA_1LE1LA_0LF0LG_---0LD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_0LD1LA_1RE1RA_0RF0RG_---0RD_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2301_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0LG_0RD1LA_0RF1RB_1LF0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_0RD0RG_0LD1RA_0LF1LB_1RF0RC_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RE_---1RA_0RD0LF_1LA1LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LE_---1LA_0LD0RF_1RA1RG_1RF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RB_0LG0RA_0LF0LC_1LA1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0LB_0RG0LA_0RF0RC_1RA1LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1RF_---1LA_1LA1LC_0RB1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD1LF_---1RA_1RA1RC_0LB1RG_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_---0LA_0LF0LC_1LB1LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_---0RA_0RF0RC_1RB1RG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_14 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RF_1LE0RA_1LA0LD_1RB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_0LD1LF_1RE0LA_1RA0RD_1LB0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2301_15 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RF_1RC0LA_0LD0RB_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LF_1LC0RA_0RD0LB_---1LG_1RA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_16 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LB_1LE0RF_0LA1LD_---1RA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RB_1RE0LF_0RA1RD_---1LA_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_17 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RG_0LE0RE_1LA1RE_1RE0LA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LG_0RE0LE_1RA1LE_1LE0RA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_18 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RC_1RE0RF_1LB1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LC_1LE0LF_1RB1RF_0RA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_19 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_20 : ~halts (TM_from_str "1RB1LF_0RC1RA_1RD0LA_0LE1RG_1LB1LE_---0LC_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1LD0RA_0RE1LG_1RB1RE_---0RC_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2301_21 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0RA_1LE0RC_1LE0LA_1LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_0LD0LA_1RE0LC_1RE0RA_1RG0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_22 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1LC_1RE0RA_1LC1RG_0LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1RC_1LE0LA_1RC1LG_0RA0RF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_23 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RC_1LE0RG_---1LC_1LA0LA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LC_1RE0LG_---1RC_1RA0RA_0LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2301_24 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RD_1LB0RG_---1LA_1LG0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LD_1RB0LG_---1RA_1RG0RG_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
