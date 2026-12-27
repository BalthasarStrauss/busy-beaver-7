(* CTL7D_5399.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5399) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LE0LD_0RB1RD_1LA0LF_0LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RE0RD_0LB1LD_1RA0RF_0RG0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LE0RD_0RB1RD_1LA0LF_0LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1RE0LD_0LB1LD_1RA0RF_0RG0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_02 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RB1LA_1RE1RF_0LC1LC_---1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1LB1RA_1LE1LF_0RC1RC_---1LG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_03 : ~halts (TM_from_str "1RB1LE_0LC1RE_1LD1LC_1RE0LG_---0RF_1RA1RF_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LE_1RD1RC_1LE0RG_---0LF_1LA1LF_1LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RG_1LD1RA_1LF1LE_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LG_1RD1LA_1RF1RE_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LE_1RE0LB_1LC0RD_1RC1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RE_1LE0RB_1RC0LD_1LC1RG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5399_06 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RC0LD_1RA1LF_1LC0LG_---0LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LC0RD_1LA1RF_1RC0RG_---0RG_0LG0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_07 : ~halts (TM_from_str "1RB1LE_1LC1LG_0LE0LD_1LC1LC_1RF0LE_1RA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0RE0RD_1RC1RC_1LF0RE_1LA---_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_08 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD1RD_1LA1RC_---0LF_0LB1RG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD1LD_1RA1LC_---0RF_0RB1LG_0LD1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RB_1LD0LA_1LA0LF_0LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_0LD1LB_1RD0RA_1RA0RF_0RG1RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LG_---1LA_0LF1LF_0RA0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RG_---1RA_0RF1RF_0LA0RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RC_0LA1RB_1LF1RE_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LC_0RA1LB_1RF1LE_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RB1LA_0LF1RD_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LB1RA_0RF1LD_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_13 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0RF_1RB1LD_1LG0LA_0LA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0LF_1LB1RD_1RG0RA_0RA0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0LA_1LD1LA_0RD1LC_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0RA_1RD1RA_0LD1RC_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_15 : ~halts (TM_from_str "1RB1LF_0LC0RA_1RG1LD_0RE0LA_1RF1RA_0LD0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LA_1LG1RD_0LE0RA_1LF1LA_0RD0LC_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5399_16 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LE_1LE0RE_0RF1RA_0RG0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RE_1RE0LE_0LF1LA_0LG0RG_0RA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_17 : ~halts (TM_from_str "1RB1LF_0RC0LC_1LD1RE_1LB0LF_1RE0RA_1LG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1RD1LE_1RB0RF_1LE0LA_1RG1RD_---0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5399_18 : ~halts (TM_from_str "1RB1LF_0RC0LC_1RD1LD_1RE0RG_1RF1RB_1LA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1LD1RD_1LE0LG_1LF1LB_1RA0RF_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_19 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1RC_0RE1RB_1LF0LG_0LA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1LC_0LE1LB_1RF0RG_0RA1RF_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_20 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD1RF_1RE0RG_1LB---_1LB0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD1LF_1LE0LG_1RB---_1RB0RG_0LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_21 : ~halts (TM_from_str "1RB1LF_1LC0LG_---0RD_1LA1RE_1RF1RC_1LA1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---0LD_1RA1LE_1LF1LC_1RA1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5399_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RF0LD_0RA1LG_0RC1RE_0LA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LF0RD_0LA1RG_0LC1LE_0RA1RC_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_23 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE0LD_1LC0LA_1LF0LG_1RB---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RE0RD_1RC0RA_1RF0RG_1LB---_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5399_24 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RD_1LE0RG_0LA1RA_0LB0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LD_1RE0LG_0RA1LA_0RB0RD_0LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
