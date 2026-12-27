(* CTL7D_5118.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5118) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1RB0RF_1RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1LB0LF_1LG1LB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5118_01 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LE1LD_0LC1LG_1RF0RG_---0RB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RE1RD_0RC1RG_1LF0LG_---0LB_0LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE1RG_1RF0LB_1LA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE1LG_1LF0RB_1RA0LB_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RE1LE_0LG1LF_1LA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LE1RE_0RG1RF_1RA0RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LG_0LA0RE_0RF1LE_1LD1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RG_0RA0LE_0LF1RE_1RD1RC_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_05 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LG_0RE1LD_1LB1LF_1LA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RG_0LE1RD_1RB1RF_1RA0LD_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_06 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RC1LD_1LG0LE_0RA---_1LD0RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LC1RD_1RG0RE_0LA---_1RD0LD_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_07 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD1RB_---0RE_0RF0LE_1RG0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LD1LB_---0LE_0LF0RE_1LG0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_08 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD1RB_---0RE_1RF1RG_1LD0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LD1LB_---0LE_1LF1LG_1RD0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5118_09 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD---_0LE1RG_1LA0LC_1LC0RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD---_0RE1LG_1RA0RC_1RC0LG_1LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5118_10 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1LF_1RE0LG_1RB1RE_0LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1RF_1LE0RG_1LB1LE_0RA0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_11 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_1LE0LG_0LF1LE_1RA0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_1RE0RG_0RF1RE_1LA0RB_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE0RA_---1RF_0LG1RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE0LA_---1LF_0RG1LG_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA0LG_1RB0LA_0RG0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA0RG_1LB0RA_0LG0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LA_1RE0LD_0RF0LE_1RA---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RA_1LE0RD_0LF0RE_1LA---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_15 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LA_0RE0LD_1RA---_1RG1RF_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RA_0LE0RD_1LA---_1LG1LF_0LC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_16 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_0RE0LD_1RA---_1RG1RF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_0LE0RD_1LA---_1LG1LF_1LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5118_17 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_1RB0RC_1RG1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_1LB0LC_1LG1LF_1RA0LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_18 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0LD_0RB0LC_0RA0LG_0RE1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0RE0RD_0LB0RC_0LA0RG_0LE1LB_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_19 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1RD_1RE1LD_1RB0LA_---0RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1LD_1LE1RD_1LB0RA_---0LG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5118_20 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0RG_0LF0LE_0LD1LE_1RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0LG_0RF0RE_0RD1RE_1LG---_1LA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_21 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA1LD_1LE1LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA1RD_1RE1RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_22 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA1RD_0RG0LB_0LF0RE_0RA0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA1LD_0LG0RB_0RF0LE_0LA0RD_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5118_23 : ~halts (TM_from_str "1RB1LD_0LC0LG_1RF1RD_1LE0LF_1LB1LD_1RA0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RG_1LF1LD_1RE0RF_1RB1RD_1LA0LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5118_24 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF0LG_1RA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF0RG_1LA0RD_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
