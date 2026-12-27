(* CTL7D_5297.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5297) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5297_00 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LF1LD_1RE0RF_---0RC_1RG0LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RF1RD_1LE0LF_---0LC_1LG0RB_1RF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_01 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LE1LD_1LC0LB_0RF1LF_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RE1RD_1RC0RB_0LF1RF_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5297_02 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_1RA1LE_0LF0LC_0LG1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_1LA1RE_0RF0RC_0RG1RA_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_03 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_------") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_04 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD1RG_0RA0LB_0LD1LF_1RC1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD1LG_0LA0RB_0RD1RF_1LC1RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_05 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD0RF_1LE0LC_1RA0LD_1RC0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD0LF_1RE0RC_1LA0RD_1LC0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5297_06 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RA0LD_0LC0LB_1RC0RF_1RE---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LA0RD_0RC0RB_1LC0LF_1LE---_------") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5297_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1LE0LB_1RF1RE_---0RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1RE0RB_1LF1LE_---0LB_------") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5297_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RD0LB_1RF1RC_---1RA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RB_1LD0RB_1LF1LC_---1LA_------") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB0LA_1RF0RG_0LF0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB0RA_1LF0LG_0RF0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5297_10 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE1LD_0RE1LC_1RF0LB_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RE1RD_0LE1RC_1LF0RB_0LA1LF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_11 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0RB_0LA1RA_1LD---_1RA1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0LB_0RA1LA_1RD---_1LA1RG_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_12 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RA_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LA_0RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_13 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_1RA---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_1LA---_------") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_14 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LA0RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RA0LB_------") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LD_1LC0LE_0LG1LA_0RD1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD1RD_1RC0RE_0RG1RA_0LD1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_16 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_0RB0LF_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_0LB0RF_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1LD_1RE0LF_1LD0RA_1RD0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RA1RD_1LE0RF_1RD0LA_1LD0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_18 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RE0RD_1LF1LB_1RA1LF_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1LE0LD_1RF1RB_1LA1RF_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_0RE0LC_1RB1LB_0RG0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_0LE0RC_1LB1RB_0LG0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LC0RG_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RC0LG_1LA---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_21 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1RA_0LE1RB_0LA0LG_1LD---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1LA_0RE1LB_0RA0RG_1RD---_1RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_22 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD0RF_1LE0LE_0LF0LD_1LG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD0LF_1RE0RE_0RF0RD_1RG1RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5297_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_0LB0LD_1RA0RF_0RE1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0RD_0RB0RD_1LA0LF_0LE1LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5297_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_1RE0LE_0LB0LF_---1LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_1LE0RE_0RB0RF_---1RA_1LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
