(* CTL7D_4764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_00 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1LE0LA_1RF1LF_1LD0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---0RD_1RE0RA_1LF1RF_1RD0LG_1LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_01 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LF_1RE0LB_1RF1RG_0LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RF_1LE0RB_1LF1LG_0RA1LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0LD_1RE1LE_1RF1RB_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0RD_1LE1RE_1LF1LB_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RA_1LE1RF_0LA0LG_1RD---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LA_1RE1LF_0RA0RG_1LD---_0RA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_04 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_0RF1LE_0LA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_0LF1RE_0RA1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_05 : ~halts (TM_from_str "1RB1LB_1RC1LD_0RD1LF_1LE0RC_0LA---_0LG1LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_0LD1RF_1RE0LC_0RA---_0RG1RC_1LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_06 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD1RG_1RF0LE_1RD1LD_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD1LG_1LF0RE_1LD1RD_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RF_1LA1LD_1LC0RC_1RG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LF_1RA1RD_1RC0LC_1LG0LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD1LE_1LG1RA_1RB0LF_1LE1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD1RE_1RG1LA_1LB0RF_1RE1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_09 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LC_1RG1LE_1RA0LE_0LF1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RC_1LG1RE_1LA0RE_0RF1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_10 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0RF_1LE---_0LG0LA_0RG0LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0LF_1RE---_0RG0RA_0LG0RE_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_0RG1RE_1RF1LF_0LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_0LG1LE_1LF1RF_0RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_12 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LF_---1RE_1LG1RB_0LD1LA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD0RF_---1LE_1RG1LB_0RD1RA_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4764_13 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1LE0RB_0LF0LB_0LC1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1RE0LB_0RF0RB_0RC1RG_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LA_1RD1LE_0LE1RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RA_1LD1RE_0RE1LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF1RE_1LG1RB_---0RE_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF1LE_1RG1LB_---0LE_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_16 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_0RB0RA_1LA0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_0LB0LA_1RA0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_17 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RF_0RA1LF_---0RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0RE0LF_0LA1RF_---0LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_18 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RB_1LE1RD_1LA1LF_0LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_0LD0LB_1RE1LD_1RA1RF_0RG0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_19 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE0LA_0RC0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_0RE0RA_0LC0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_20 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RF1RA_0RG0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LF1LA_0LG0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4764_21 : ~halts (TM_from_str "1RB1LD_1LC0LC_0RA1LB_1RD0RE_0RF0RA_0LG---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_0LA1RB_1LD0LE_0LF0LA_0RG---_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_22 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RD1LC_0RF1LE_---0LC_0RA1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LD1RC_0LF1RE_---0RC_0LA1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LB0LA_0RG1RF_---1RB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RB0RA_0LG1LF_---1LB_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4764_24 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1LD_1LE0LA_1RB0RF_0LE1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---1RD_1RE0RA_1LB0LF_0RE1LG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
