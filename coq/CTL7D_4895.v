(* CTL7D_4895.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4895) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_00 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0RB_1LE1LF_1RE0LF_0LD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0LB_1RE1RF_1LE0RF_0RD1LA_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_01 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RG_1RE1RF_1LD0RB_---0LC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0LG_1LE1LF_1RD0LB_---0RC_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD1RA_1LE1RD_0LF0LA_1LD---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0LD1LA_1RE1LD_0RF0RA_1RD---_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_03 : ~halts (TM_from_str "1RB0LA_1LC0LF_---0RD_1RE1LE_1LA0RG_1RC1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_---0LD_1LE1RE_1RA0LG_1LC1RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1RG0LE_1LF---_0LD1LE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1LG0RE_1RF---_0RD1RE_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4895_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RE1LA_1LC1LE_0RF1RA_---0RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LE1RA_1RC1RE_0LF1LA_---0LG_1RC1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_06 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD1LC_1RE0LF_1RA1RF_1RE0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD1RC_1LE0RF_1LA1LF_1LE0LE_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_07 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_1LE1RD_1RC1LF_0LD0LE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_1RE1LD_1LC1RF_0RD0RE_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_08 : ~halts (TM_from_str "1RB0LA_1RC0LG_0LD0RG_1RF1LE_1LA1LF_1LE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0RD0LG_1LF1RE_1RA1RF_1RE0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_09 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB1RE_1LB0LB_0RG0RF_0RA0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB1LE_1RB0RB_0LG0LF_0LA0RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_10 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB1RE_1LB0LB_0RG0RF_0RA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB1LE_1RB0RB_0LG0LF_0LA1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_11 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD1RF_1RE1RD_1LB0LB_---0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD1LF_1LE1LD_1RB0RB_---0LG_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_12 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD1RF_---1LE_1LB0LB_0RC0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD1LF_---1RE_1RB0RB_0LC0LG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_13 : ~halts (TM_from_str "1RB0LB_0LB0RC_1LD0RG_1RE1LC_0LD0RF_1LE1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB0LC_1RD0LG_1LE1RC_0RD0LF_1RE1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_15 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RD1LB_1RD0RE_1RF0RG_1LB0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LD1RB_1LD0LE_1LF0LG_1RB0LF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_16 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RB1LE_1LA0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LB1RE_1RA0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_17 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1LD_1RE1LF_---1RF_1LA0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LC1RD_1LE1RF_---1LF_1RA0LG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_18 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA0LD_0RE1RG_1RF---_1LB1RB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA0RD_0LE1LG_1LF---_1RB1LB_0LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_19 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA1RD_0LB0RE_0RG1RF_1LB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA1LD_0RB0LE_0LG1LF_1RB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4895_20 : ~halts (TM_from_str "1RB0LB_0RC0LA_1RD0LC_1LE0RF_1LC0LE_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1LD0RC_1RE0LF_1RC0RE_0LG---_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_21 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LF0RD_1RE---_1RF0RC_0RA0LG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RF0LD_1LE---_1LF0LC_0LA0RG_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_22 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD1RC_1LE0RD_1LF1LA_0LE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_1RD1LC_1RE0LD_1RF1RA_0RE1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_23 : ~halts (TM_from_str "1RB0LB_1LC0LB_0RG0LD_1LE0RG_0RE0LF_1LA---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_0LG0RD_1RE0LG_0LE0RF_1RA---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4895_24 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1RG_0LF0LA_1RG0LD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_1RE1LG_0RF0RA_1LG0RD_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
