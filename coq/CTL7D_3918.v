(* CTL7D_3918.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3918) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_00 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1LA_1RE0RG_1LF0LC_1LD0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_0RD1RA_1LE0LG_1RF0RC_1RD0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3918_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_0RD0LA_0LD1LE_1RA0LG_1RA---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_0LD0RA_0RD1RE_1LA0RG_1LA---_0RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_02 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RD_0LD1LE_1RA0LE_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LD_0RD1RE_1LA0RE_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_03 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE1RA_1LC1LE_0RE1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RC_0RE1LA_1RC1RE_0LE1RC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3918_04 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1RE_1LB0LD_1RA1LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD1LE_1RB0RD_1LA1RD_1LA0LG_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_05 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LD_1RE1LG_1LB0LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RD_1LE1RG_1RB0RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3918_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD1RA_1LE1LD_1LB1LF_1RD0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0LD1LA_1RE1RD_1RB1RF_1LD0LC_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LG1RD_0RC1RE_1LF1RA_0LA0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG1LD_0LC1LE_1RF1LA_0RA0RC_0RF1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_08 : ~halts (TM_from_str "1RB0RF_1LC---_1RG1LD_1RE0LC_0RA1RF_1LC0LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LG1RD_1LE0RC_0LA1LF_1RC0RD_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_09 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_1RA1LE_1LB---_1LG0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_1LA1RE_1RB---_1RG0RG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_10 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RE1LD_1LC0LC_1LG1LF_1LA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LE1RD_1RC0RC_1RG1RF_1RA1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RB0LD_1LE0LB_1RF0LG_---1RG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LB0RD_1RE0RB_1LF0RG_---1LG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LG1LA_1LC0RE_1RA---_1RF0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RG1RA_1RC0LE_1LA---_1LF0RD_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3918_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_1LC0LC_0RG1RF_0LA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_1RC0RC_0LG1LF_0RA1LA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RC0LD_1LB0RE_1RA---_0RG0LB_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1LC0RD_1RB0LE_1LA---_0LG0RB_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_15 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LD_1RE0LG_1RA---_0RD0RC_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RD_1LE0RG_1LA---_0LD0LC_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_16 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA1RD_1RA0LB_1RC1LB_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA1LD_1LA0RB_1LC1RB_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LB1RD_0LE1LD_0RA0LG_1RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RB1LD_0RE1RD_0LA0RG_1LC1LB_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF1LD_0RE0LC_0RG1LB_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF1RD_0LE0RC_0LG1RB_0LG0RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LF0LD_1LE0LB_1RA1RC_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0RF0RD_1RE0RB_1LA1LC_1LE0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RG1LD_1RE0LD_1RA0LE_1RA1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LG1RD_1LE0RD_1LA0RE_1LA1LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_0LC0LA_1RA0RB_0LA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_0RC0RA_1LA0LB_0RA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_22 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_0RG---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_0LG---_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3918_24 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LA1LD_1RE0LF_1RB1RD_1LC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RA1RD_1LE0RF_1LB1LD_1RC0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
