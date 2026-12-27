(* CTL7D_5082.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5082) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_---1LD_1RC0RE_0LF0LE_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---1RD_1LC0LE_0RF0RE_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_01 : ~halts (TM_from_str "1RB1LF_1LC1LB_0RC0LD_1RD0RE_1RA0RB_---0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_0LC0RD_1LD0LE_1LA0LB_---0RG_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5082_02 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0RE_0RC1RC_1LD0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RD_1RA0LE_0LC1LC_1RD0RG_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5082_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0RE_0RC1RC_1LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RD_1RA0LE_0LC1LC_1RG1RC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_04 : ~halts (TM_from_str "1RB1LF_1LC1LC_1LA0RD_1RC0LE_1RD1LG_1RD0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RC_1RA0LD_1LC0RE_1LD1RG_1LD0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5082_05 : ~halts (TM_from_str "1RB1LF_1LC1LF_1LD0LC_1RE0LA_0RA1RD_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1RD0RC_1LE0RA_0LA1LD_1LF1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_06 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LF1LD_1RE0LC_---1RD_1RG0RB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RF1RD_1LE0RC_---1LD_1LG0LB_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_07 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0RG1RC_1LA0RA_0LC---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0LG1LC_1RA0LA_0RC---_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_08 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG1LD_0LE0LA_1RF0LE_0RB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LG1RD_0RE0RA_1LF0RE_0LB0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LE1LA_1RC0RA_0LC1LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RE1RA_1LC0LA_0RC1RG_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_10 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LA1LD_0RE0RB_0LC1LE_1LG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RA1RD_0LE0LB_0RC1RE_1RG1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5082_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RG1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5082_12 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LD0LC_1RE0RA_1RF1RD_0LA1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RD0RC_1LE0LA_1LF1LD_0RA1LG_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0LA_0RA0RE_0LG0RG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0RA_0LA0LE_0RG0LG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RE_1LF1LC_0RF0LA_0RG0LG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LE_1RF1RC_0LF0RA_0LG0RG_1LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_15 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RD_1LE1RG_0LF0RA_0LA0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LD_1RE1LG_0RF0LA_0RA0RG_1RF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_16 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RG_1LE0RE_0RA0LF_0LG1LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LG_1RE0LE_0LA0RF_0RG1RF_0LG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_17 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RC_1LC0RE_0LF0RD_1LG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LC_1RC0LE_0RF0LD_1RG1RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_18 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RC_1RE0RB_1LF0RG_1LB1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LC_1LE0LB_1RF0LG_1RB1RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_19 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RC_1RE0RB_1LF1RG_1LB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LC_1LE0LB_1RF1LG_1RB1RA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5082_20 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RA_1RE1RA_0LA0RG_1LC0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LA_1LE1LA_0RA0LG_1RC0RF_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_21 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_0LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_0RG0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_22 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_1LG0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_1RG0RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_23 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_1LG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_1RG0RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5082_24 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RC_0LB0LE_1RF0LD_0LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LC_0RB0RE_1LF0RD_0RG0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
