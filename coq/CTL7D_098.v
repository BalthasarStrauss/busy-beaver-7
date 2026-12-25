(* CTL7D_098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 98) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD---_0RG1RE_1RG0LB_1LE1LF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD---_0LG1LE_1LG0RB_1RE1RF_1LA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_01 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0LE_0RE---_1RF1LC_0RG1RA_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0RE_0LE---_1LF1RC_0LG1LA_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_02 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD---_1RA0LE_1RF1LE_0LG1LF_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD---_1LA0RE_1LF1RE_0RG1RF_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_03 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD---_1RA0LE_1RF1LE_0LG1LF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD---_1LA0RE_1LF1RE_0RG1RF_0LD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD---_1RA0LE_1RF1LE_0LG1LF_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD---_1LA0RE_1LF1RE_0RG1RF_0LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_05 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0LG_0LD0LE_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0RG_0RD0RE_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RD_0LE0LD_0RF0LA_1LE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LD_0RE0RD_0LF0RA_1RE1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_098_07 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD---_1RE1LF_1LA0RB_1LA0LF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD---_1LE1RF_1RA0LB_1RA0RF_0LE1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_08 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LC_1RA0LE_1LC1RF_0LB1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0RC_1LA0RE_1RC1LF_0RB1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_098_09 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RF0LA_0LB0LC_0RG1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_1LF0RA_0RB0RC_0LG1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_098_10 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_1RF0LE_1LC0LC_0RG1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_1LF0RE_1RC0RC_0LG1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_11 : ~halts (TM_from_str "1RB0RE_0LC0LA_---0LD_1LA1LC_1LF1RE_0LG0LB_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RA_---0RD_1RA1RC_1RF1LE_0RG0RB_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE1LD_0LE---_1RF0LB_0RA0RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE1RD_0RE---_1LF0RB_0LA0LF_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1RD_1LE0LB_1RA0LF_0LG0LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_---1LD_1RE0RB_1LA0RF_0RG0RD_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1RD_1LE1LB_1RA0LF_0LG0LD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_---1LD_1RE1RB_1LA0RF_0RG0RD_0LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_098_15 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RA1LD_0LC1LD_1RF1LE_---0RG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1LA1RD_0RC1RD_1LF1RE_---0LG_1LC1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_16 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LD1LC_1RA1RG_---0RF_1LB1LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_1RD1RC_1LA1LG_---0LF_1RB1RA_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_17 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LE0RD_1LB---_1LF0LB_1RF0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RE0LD_1RB---_1RF0RB_1LF0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_18 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LE1RD_1LD0LC_1LF0LB_1RF0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RE1LD_1RD0RC_1RF0RB_1LF0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_19 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF1RD_1LE0LC_1LC0LD_0RD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1LF1LD_1RE0RC_1RC0RD_0LD0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_20 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LF1LD_1LE0LC_1RA1RE_---1LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LD_0RF1RD_1RE0RC_1LA1LE_---1RG_1LD1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_21 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LD1LC_1LE0LE_1RF0LC_0RD0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1RD1RC_1RE0RE_1LF0RC_0LD0LA_---1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_22 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LE0RD_1LB1RE_1LF0LB_1RF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1RE0LD_1RB1LE_1RF0RB_1LF0LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_098_23 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LE1RD_0RB0LE_---0LF_1LG1LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LG_1RE1LD_0LB0RE_---0RF_1RG1RA_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_098_24 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0LE_1RC0LC_1RF1LE_0RG1RA_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0RE_1LC0RC_1LF1RE_0LG1LA_0LD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
