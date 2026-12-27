(* CTL7D_4776.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4776) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_00 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA0LF_1RD0RB_1LC1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA0RF_1LD0LB_1RC1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_01 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD1LC_0RA0LF_1RD0RB_1RB1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RD1RC_0LA0RF_1LD0LB_1LB1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_02 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD1LC_0RF1LE_0LC1LE_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD1RC_0LF1RE_0RC1RE_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_0LD0RG_1LE---_1LF1LD_1LG1LA_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_0RD0LG_1RE---_1RF1RD_1RG1RA_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4776_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RG_1LE0RB_1RF1LE_1RD1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LG_1RE0LB_1LF1RE_1LD1RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4776_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RG_1LA0LF_1LD1LC_0LA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LG_1RA0RF_1RD1RC_0RA1LB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1RE_1LD1LA_1RG0RA_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA1LE_1RD1RA_1LG0LA_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0LA_1LE0RG_0LF0LD_0RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0RA_1RE0LG_0RF0RD_0LA0LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4776_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RA_1LA1LF_1RC0LD_0LG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_0RD1LA_1RA1RF_1LC0RD_0RG0LE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0LE_1LE1LF_0RA1LD_0LD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD0RE_1RE1RF_0LA1RD_0RD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RE_1LE1LF_0RA1LD_0LD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LE_1RE1RF_0LA1RD_0RD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE1RD_1LA1RA_1RF0LC_1RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE1LD_1RA1LA_1LF0RC_1LG0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LE1LD_1LG0RA_1RF0LC_1RD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RE1RD_1RG0LA_1LF0RC_1LD0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_13 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE0LD_1LC1LG_1RF0LC_0RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE0RD_1RC1RG_1LF0RC_0LA0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE0RD_---1LC_1LA0LG_1RB1RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE0LD_---1RC_1RA0RG_1LB1LG_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RB1RC_1LA0LA_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LB1LC_1RA0RA_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_16 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_0LB1LF_1RC1LE_1LB1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA0RD_0RB1RF_1LC1RE_1RB1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_17 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA0LD_0LB1LF_1RC1LG_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA0RD_0RB1RF_1LC1RG_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_1LA0RF_1LG0RB_1RD1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1LB_1RA0LF_1RG0LB_1LD1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_19 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LG1LD_0RA0LC_1LA---_0RD1RA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RG1RD_0LA0RC_1RA---_0LD1LA_1LD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_20 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_0LA0RB_1LC0LA_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_0RA0LB_1RC0RA_0LA1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_21 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RB_1LE0RG_1LF0LF_1RC0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LB_1RE0LG_1RF0RF_1LC0RE_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_22 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_0RF0LE_1LG1RF_1LB0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_0LF0RE_1RG1LF_1RB0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_23 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4776_24 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RA_1LE1RG_1RF1LA_1RB1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LA_1RE1LG_1LF1RA_1LB1RC_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
