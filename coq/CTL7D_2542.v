(* CTL7D_2542.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2542) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_00 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RF_1LB0RE_0LA0RG_1RG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LF_1RB0LE_0RA0LG_1LG---_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RE_0LA0LG_1LA0LF_1LD1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LE_0RA0RG_1RA0RF_1RD1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LG_1LE0RF_---1LA_1RD1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RG_1RE0LF_---1RA_1LD1RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1RB_1LA0RF_0LB---_0LA0RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD1LB_1RA0LF_0RB---_0RA0LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RE_0LA0RD_1RD0LF_0LB0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LE_0RA0LD_1LD0RF_0RB0RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LF_1LA1LD_1RA0LC_0LG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RF_1RA1RD_1LA0RC_0RG1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_06 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LC0LF_0LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RC0RF_0RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1RF_1LF0LG_0LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1LF_1RF0RG_0RC1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_1LA1LD_0LD0LG_1RA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LF_1RA1RD_0RD0RG_1LA1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_09 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1LC_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1RC_1RA0LC_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LE0RG_1LA0LF_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RE0LG_1RA0RF_---1RG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0RC_0LA1LF_0LG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0LC_0RA1RF_0RG0LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RE_0LE1LG_1RA0LF_0LC0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LE_0RE1RG_1LA0RF_0RC0RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_0LA0LG_1LA0LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_0RA0RG_1RA0RC_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD1LE_1LE---_1LF0RC_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD1RE_1RE---_1RF0LC_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_15 : ~halts (TM_from_str "1RB1LE_1LC0LD_1LA0RD_1RC1LD_1LF0LG_---0LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1RA0LD_1LC1RD_1RF0RG_---0RG_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2542_16 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RC1LD_1RE1LB_---0RF_0LD1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LC1RD_1LE1RB_---0LF_0RD1LG_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_17 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LC_---0LF_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RC_---0RF_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_18 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LC1LF_1LG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RC1RF_1RG0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_19 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LF0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RF0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_20 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF0LD_1RE1LA_1RF1RC_---1RB_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF0RD_1LE1RA_1LF1LC_---1LB_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_21 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LB0RD_1RC1LD_1LG0LF_1LD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1RB0LD_1LC1RD_1RG0RF_1RD0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_22 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_0RE0LF_1RE0RB_1RA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_0LE0RF_1LE0LB_1LA1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2542_23 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RB_0LA0RB_0LG0LF_0LA0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD1LB_0RA0LB_0RG0RF_0RA0RG_1RC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2542_24 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RG_1LE0LF_0LD0LB_1RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD1LG_1RE0RF_0RD0RB_1LA1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
