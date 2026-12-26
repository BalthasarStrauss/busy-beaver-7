(* CTL7D_1639.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1639) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_1RE0RA_0RG0RF_1LC0LA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_1LE0LA_0LG0LF_1RC0RA_1RF1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RG_0LE---_1LF1LE_0RA1LD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LG_0RE---_1RF1RE_0LA1RD_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LA_0LE1LF_1RB1LD_1LA---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RA_0RE1RF_1LB1RD_1RA---_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RG_0LE1LD_0LF1LC_1RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LG_0RE1RD_0RF1RC_1LG---_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RG_1LE1RD_0LF0LE_0RG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LG_1RE1LD_0RF0RE_0LG1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1639_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD1LC_1LE0LA_0RA1RF_---0LC_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD1RC_1RE0RA_0LA1LF_---0RC_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD---_1RE0RE_1RF1LF_1LD0RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD---_1LE0LE_1LF1RF_1RD0LA_1RA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_07 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LC0LD_1RE0RB_0LF0RD_---1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RC0RD_1LE0LB_0RF0LD_---1RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0LD_0RE---_1RF1LG_1LA0LB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0RD_0LE---_1LF1RG_1RA0RB_1RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1RD_0LE0LF_0RF1LE_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1LD_0RE0RF_0LF1RE_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_10 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD---_0RE0RA_1RA1RF_1RG1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD---_0LE0LA_1LA1LF_1LG1RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_11 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LC1RD_1LB---_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RC1LD_1RB---_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_12 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD0RD_1LE1LC_1LA0LE_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_0RD0LD_1RE1RC_1RA0RE_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_13 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1RF_1RE1LD_1LF0RD_0LA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1LF_1LE1RD_1RF0LD_0RA1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1639_14 : ~halts (TM_from_str "1RB0LG_1LB1RC_---1RD_1LE1RF_1LA1LE_1RG0RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_---1LD_1RE1LF_1RA1RE_1LG0LA_0LB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_15 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_16 : ~halts (TM_from_str "1RB0LG_1LC---_1RA1RD_0RC1RE_1RF0RF_0LA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LA1LD_0LC1LE_1LF0LF_0RA0RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_17 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_0RE1RD_1RF1LC_1RA1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RC_0LE1LD_1LF1RC_1LA1LF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_18 : ~halts (TM_from_str "1RB0LG_1LC0LC_1LE0LD_1RE1RF_0RF1LA_1LB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1RE0RD_1LE1LF_0LF1RA_1RB1LD_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0LD_1LE1LD_0RF0LA_0RA1RF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---0RD_1RE1RD_0LF0RA_0LA1LF_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA0RD_0RA1RE_1LF0LC_1LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA0LD_0LA1LE_1RF0RC_1RC1RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1639_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1RB_0RF1LE_0LA1LF_1RB---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1LB_0LF1RE_0RA1RF_1LB---_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1639_22 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LF0RD_0LA1LE_1RB---_0RA1LD_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RF0LD_0RA1RE_1LB---_0LA1RD_0RF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_23 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1639_24 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1LE1LD_0RB1LA_1RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1RE1RD_0LB1RA_1LD---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
