(* CTL7D_6787.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6787) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_0LD1RB_1RE0LA_1LF---_1RC1LF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_0RD1LB_1LE0RA_1RF---_1LC1RF_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LB1LC_0RE1RE_---0RF_1LF1RA_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RB1RC_0LE1LE_---0LF_1RF1LA_0LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_02 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RA_1LE---_0RB1LF_1LB0LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LA_1RE---_0LB1RF_1RB0RA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_03 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LA_0RD1RE_0RF---_0LA0RD_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1LD1RA_0LD1LE_0LF---_0RA0LD_0LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_04 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LA0RD_0RE0LF_0RB1RA_1RD1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1RA0LD_0LE0RF_0LB1LA_1LD1RD_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6787_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE1RD_0LF0LG_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE1LD_0RF0RG_1RG---_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LF0RD_0LG0RE_1RF0LG_0LA---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RF0LD_0RG0LE_1LF0RG_0RA---_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6787_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1LE0RB_1RA0LF_1RE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1RE0LB_1LA0RF_1LE1RG_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_08 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RE_1RE0RA_0LF0LA_0RB0LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LE_1LE0LA_0RF0RA_0LB0RA_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_1LE1LB_0LF1LE_1RB---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_1RE1RB_0RF1RE_1LB---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_10 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD---_1RE0RG_1LF0LF_0LB1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_0LD---_1LE0LG_1RF0RF_0RB1RF_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6787_11 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RD1LC_0RA0LE_1LB1LE_---0LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LD1RC_0LA0RE_1RB1RE_---0RG_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6787_12 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1LA0LC_1LA0LF_1LB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_0RE1RD_1RA0RC_1RA0RF_1RB0RG_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_13 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RD0LB_1LE---_0RG0RA_1LC0RE_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LD0RB_1RE---_0LG0LA_1RC0LE_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_14 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_1LB1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_1RB1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_15 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1RG_1LE1LD_0RA0LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1LG_1RE1RD_0LA0RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_16 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0LC_0RE0RA_1RF0LF_1LE0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0RC_0LE0LA_1LF0RF_1RE0LG_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_17 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LG_1RE0RA_1LF---_1LG1LB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0RG_1LE0LA_1RF---_1RG1RB_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_18 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RE_0RA0RB_---0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LE_0LA0LB_---0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_19 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG0RE_---0RF_0RB0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG0LE_---0LF_0LB0RD_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG1RE_---0LF_0RG0RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG1LE_---0RF_0LG0LF_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_21 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RG0RE_---0RF_0RB1LD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LG0LE_---0LF_0LB1RD_0RF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6787_22 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD0RE_1RE1LA_0RF0LC_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD0LE_1LE1RA_0LF0RC_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6787_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0LE1RF_0LF0LC_1LB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0RE1LF_0RF0RC_1RB0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6787_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LE1LD_1LE1LB_0RA0LF_1LG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RE1RD_1RE1RB_0LA0RF_1RG0LB_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
