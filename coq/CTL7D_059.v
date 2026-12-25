(* CTL7D_059.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 59) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_00 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_01 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RF_0LB1RB_0LA1RF_1RG0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LF_0RB1LB_0RA1LF_1LG0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD1LE_0RE0RC_1RA0RF_1RG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD1RE_0LE0LC_1LA0LF_1LG1RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_03 : ~halts (TM_from_str "1RB0LA_1LC---_0RE0LD_1RC1LE_1RE1RF_1LG0LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LE0RD_1LC1RE_1LE1LF_1RG0RC_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_059_04 : ~halts (TM_from_str "1RB0LA_1LC---_1RA0LD_0RE1LC_1RF1RG_1LD0RD_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1LA0RD_0LE1RC_1LF1LG_1RD0LD_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_05 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LA0LC_---1LE_1RE0RF_1RF0LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RA0RC_---1RE_1LE0LF_1LF0RG_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LA0LC_1RF0LE_0RG1RA_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RA0RC_1LF0RE_0LG1LA_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG1RD_0RC0LE_1RA1LF_0RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RG1LD_0LC0RE_1LA1RF_0LC1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_---0LD_1LA0LG_1RE1RF_1LG0LC_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---0RD_1RA0RG_1LE1LF_1RG0RC_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0LF_1RA1RE_1LC0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA0RF_1LA1LE_1RC0RG_1RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA0LG_1RF1LA_0LD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA0RG_1LF1RA_0RD0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA1RD_1LF0RB_1RG1RD_0LC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA1LD_1RF0LB_1LG1LD_0RC0RD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_12 : ~halts (TM_from_str "1RB0LA_1LC0RF_---1LD_0LE0RF_1LA0RG_1RE0RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---1RD_0RE0LF_1RA0LG_1LE0LC_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_059_13 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RD0LD_1LE1LD_0RF1RA_0LC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0LD0RD_1RE1RD_0LF1LA_0RC1LA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_14 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RE1LD_0LB0LA_1RG0RF_0RF0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LE1RD_0RB0RA_1LG0LF_0LF0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_15 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LC_0RG1RE_1RD0LF_---0LE_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RC_0LG1LE_1LD0RF_---0RE_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_16 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RG1LD_1RE1RA_1RG0LF_1RC0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_0LG1RD_1LE1LA_1LG0RF_1LC0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_17 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0RD_1RB0RB_1LF0LB_0LD1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0LD_1LB0LB_1RF0RB_0RD1RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_18 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RA1LD_1LE0LC_1RF0RA_---0RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LA1RD_1RE0RC_1LF0LA_---0LG_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_059_19 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0LB_1RB1RF_1RE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0RB_1LB1LF_1LE0LG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_20 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RE1LD_0LB1LG_1RA0RC_0RE---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LE1RD_0RB1RG_1LA0LC_0LE---_1RG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_21 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA1LE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA1RE_0LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_059_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0RG0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0LG0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_23 : ~halts (TM_from_str "1RB0LA_1RC0RG_0LD0RA_---1LE_1LF0LB_1LA1LC_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0RD0LA_---1RE_1RF0RB_1RA1RC_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_059_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD1RA_0RE0RB_1LE1LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD1LA_0LE0LB_1RE1RF_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
