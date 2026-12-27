(* CTL7D_5411.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5411) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5411_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LB_1RE1RF_1RF1RE_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RB_1LE1LF_1LF1LE_0LG1LA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD0RG_1LD0LE_1RF1LE_0RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD0LG_1RD0RE_1LF1RE_0LA0RD_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD0RG_1LD0LE_1RF1LE_0RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD0LG_1RD0RE_1LF1RE_0LA0RG_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1RG_1LD0LE_1RF1LE_0RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD1LG_1RD0RE_1LF1RE_0LA0RD_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_04 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD1RG_1LD0LE_1RF1LE_0RA0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD1LG_1RD0RE_1LF1RE_0LA0RD_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LG_0LF0LE_1LD1LC_0RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RG_0RF0RE_1RD1RC_0LA0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_06 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LE1LD_1LC0LE_1RF1LG_1RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1RE1RD_1RC0RE_1LF1RG_1LA0LF_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_07 : ~halts (TM_from_str "1RB0RE_0LC1RE_0RA1LD_0LC1LF_1RA0LC_1LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0LA1RD_0RC1RF_1LA0RC_1RG0LB_---1RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_08 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD0LF_1RA0RG_1RF0RD_1LC1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1RD0RF_1LA0LG_1LF0LD_1RC1LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_09 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RD_1LE0LA_0LF0LB_1RA---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_0RD1LD_1RE0RA_0RF0RB_1LA---_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0RE0LC_1RA0LF_1LE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_0LE0RC_1LA0RF_1RE1RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RE1LD_0LE1LC_1RF0LC_1RA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LE1RD_0RE1RC_1LF0RC_1LA1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD1LB_0RG0LE_---1RF_1LG0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LD1RB_0LG0RE_---1LF_1RG0RG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_13 : ~halts (TM_from_str "1RB0RE_1RC0RC_0LD0RA_0RB1LE_1LF1LC_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_0RD0LA_0LB1RE_1RF1RC_1RG0RA_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5411_14 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD1RG_0LB1RA_1LF0RD_1LB0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD1LG_0RB1LA_1RF0LD_1RB0RE_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5411_15 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD0RA_1RD1LC_1LF---_0LG0RD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_0RD0LA_1LD1RC_1RF---_0RG0LD_0RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5411_16 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LD0LD_1LE0RD_0LF1LG_0RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_0RD0RD_1RE0LD_0RF1RG_0LA0RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_17 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE1LF_0RA1RE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE1RF_0LA1LE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5411_18 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1RF_1LE1RA_1RD0LG_1LD0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1LF_1RE1LA_1LD0RG_1RD0LC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_19 : ~halts (TM_from_str "1RB0RF_1LB1RC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_20 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LA1LD_0RB0LG_1RD0LG_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RA1RD_0LB0RG_1LD0RG_---1LG_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_21 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RD0LD_1RE0LG_1RA---_1RA0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_0LD0RD_1LE0RG_1LA---_1LA0RC_0LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5411_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_0RE1LB_1LA---_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RB_0LE1RB_1RA---_1LG0RE_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LB_1LF1RE_1RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RB_1RF1LE_1LA0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5411_24 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_1LE0LG_0RB---_0LF1RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_1RE0RG_0LB---_0RF1LC_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
