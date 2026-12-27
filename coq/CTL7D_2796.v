(* CTL7D_2796.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2796) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RB_1LE0LA_0LG1LB_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LB_1RE0RA_0RG1RB_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1LA0LD_0LF0LA_0LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_1RA0RD_0RF0RA_0RG0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_02 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_1RB0LA_1RF1LE_---1LD_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_1LB0RA_1LF1RE_---1RD_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_03 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RG_1LF0LA_0LD0RA_1RF0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LG_1RF0RA_0RD0LA_1LF0RE_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD1RC_1LE1RB_0LA1LA_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD1LC_1RE1LB_0RA1RA_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_1LA0LE_1LC1LF_0RG1LA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD---_1RA0RE_1RC1RF_0LG1RA_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LC0RG_1LG0RB_1RE---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0RA_1RC0LG_1RG0LB_1LE---_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_07 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0RF_1LE---_1LA0LE_0RG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0LF_1RE---_1RA0RE_0LG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_08 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_09 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LF_1LE1LD_1RF0RG_---0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RF_1RE1RD_1LF0LG_---0LA_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LG0RD_1LE0RC_0LF0LA_0RB0LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RG0LD_1RE0LC_0RF0RA_0LB0RF_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_11 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RC0RD_1LE1RD_1LA0LG_1LB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RB_1LC0LD_1RE1LD_1RA0RG_1RB0RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_12 : ~halts (TM_from_str "1RB1LF_0LC0RD_---0RD_0LE1RD_1LA0RG_0RG0LB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_---0LD_0RE1LD_1RA0LG_0LG0RB_1RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_13 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LE1LA_1LC1RD_1LA0RF_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RE1RA_1RC1LD_1RA0LF_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LE0RF_1RB1RA_1LG0LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---1RD_1RE0LF_1LB1LA_1RG0RD_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_15 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LE1RG_0LF0LF_0LA0RE_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RE1LG_0RF0RF_0RA0LE_0LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_16 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_1LE---_1LG1RA_0LA1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LA_1RE---_1RG1LA_0RA1RC_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2796_17 : ~halts (TM_from_str "1RB1LF_0RC1RB_0RD0RA_1LE0RC_1LE0LA_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_0LD0LA_1RE0LC_1RE0RA_0RG0RD_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_18 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_0RE1LA_---1RF_1LB0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD1LC_0LE1RA_---1LF_1RB0RG_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_19 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RB1RD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LB1LD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_20 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LE1LD_1LC1LE_1RA0RG_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RE1RD_1RC1RE_1LA0LG_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2796_21 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD0LB_1RE0RC_0LE1LA_0LA0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LD0RB_1LE0LC_0RE1RA_0RA0LF_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2796_22 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_23 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LA0RE_1RB1LE_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RA0LE_1LB1RE_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2796_24 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LA_0LG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RA_0RG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
