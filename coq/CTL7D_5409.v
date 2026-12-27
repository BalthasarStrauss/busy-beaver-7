(* CTL7D_5409.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5409) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0RD_---0RC_1LA0RG_1LC0LF_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0LD_---0LC_1RA0LG_1RC0RF_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0RD_---0RC_1LF0RG_1LC0LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0LD_---0LC_1RF0LG_1RC0RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LF0RE_1RD0RG_1LA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RF0LE_1LD0LG_1RA0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5409_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD1LE_0LA1LD_0RG0RB_1RF1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD1RE_0RA1RD_0LG0LB_1LF1LE_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF1LA_1LE0RC_0RC0LB_1RA0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF1RA_1RE0LC_0LC0RB_1LA0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD1LA_1LD1LE_0RB1LF_0LA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD1RA_1RD1RE_0LB1RF_0RA0RG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_06 : ~halts (TM_from_str "1RB0LG_0RC1LG_1RD1RC_1LE0RA_---1LF_1LA0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1LD1LC_1RE0LA_---1RF_1RA0RD_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5409_07 : ~halts (TM_from_str "1RB0LG_1RC0LD_1LB0RE_1LB1LD_1RA1RF_0RG1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1RB0LE_1RB1RD_1LA1LF_0LG1RG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_08 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_0LF0LE_0RA0LC_1RE---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_0RF0RE_0LA0RC_1LE---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5409_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1LE1RD_1LA1LE_1RA1LA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1RE1LD_1RA1RE_1LA1RA_0LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5409_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD---_1LE0RE_0RF0LE_0LB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD---_1RE0LE_0LF0RE_0RB0RG_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5409_11 : ~halts (TM_from_str "1RB0RA_0LC1LF_0RE1LD_0LC0LD_1RA1RG_---1LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_0LE1RD_0RC0RD_1LA1LG_---1RE_1LF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0RD_0LF0LE_1LD---_0RC1LG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0LD_0RF0RE_1RD---_0LC1RG_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1RC_1LF0LE_1LG0LC_0RA---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD1LC_1RF0RE_1RG0RC_0LA---_0RC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_14 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD1RB_1LE1RA_1LG1LF_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD1LB_1RE1LA_1RG1RF_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_15 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LG_0LF0LA_0LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RG_0RF0RA_0RB1RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_16 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LG_0LF0LA_0LB1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RG_0RF0RA_0RB1RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_17 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RA1LC_1RG0RF_1RA1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LA1RC_1LG0LF_1LA1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_18 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_19 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RE1LC_1RF0RG_1RB1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LE1RC_1LF0LG_1LB1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_20 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_1LE1LC_0RB1LG_0RC1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_1RE1RC_0LB1RG_0LC1LF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_21 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_1LE1LC_0RC1RF_1RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_1RE1RC_0LC1LF_1LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5409_22 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LD1RA_1LE1LC_0RF---_0LC1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RD1LA_1RE1RC_0LF---_0RC1LG_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5409_23 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RE_1RF1LC_---1LC_0RA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LE_1LF1RC_---1RC_0LA0RG_1LD0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5409_24 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD0RG_1LE1LF_---0LB_1LE0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD0LG_1RE1RF_---0RB_1RE0RC_0RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
