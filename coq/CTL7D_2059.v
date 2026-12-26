(* CTL7D_2059.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2059) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RA0LD_1RA1LF_0LG0RC_0LB---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1LA0RD_1LA1RF_0RG0LC_0RB---_1RC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LG1RD_0RC1LE_---0LF_1RD0LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RG1LD_0LC1RE_---0RF_1LD0RD_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0LE0LA_0RF0LF_1LB---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LA0RD_0RE0RA_0LF0RF_1RB---_0LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LB_0LE0LG_1RF0LC_0RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD1RB_0RE0RG_1LF0RC_0LA0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1RE0LF_0RC0RG_1LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_1LE0RF_0LC0LG_1RD0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2059_05 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB1LE_1RF0LD_0LG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RE0RD_1RB1RE_1LF0RD_0RG1LA_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LC0LE_1LF1RE_0LG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1LA0RD_1RC0RE_1RF1LE_0RG0RC_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_07 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE1LD_1RB0LC_0RF1RF_1RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0RE1RD_1LB0RC_0LF1LF_1LA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_08 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RA_1LE0LA_0LF0LE_1RG0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1LD0LA_1RE0RA_0RF0RE_1LG0RD_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_09 : ~halts (TM_from_str "1RB0RA_1RC0LE_0RD---_1RE1LD_1LF1RG_1LD0LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_0LD---_1LE1RD_1RF1LG_1RD0RF_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_10 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD0RB_0RE0LC_1LF1LG_1LB0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD0LB_0LE0RC_1RF1RG_1RB0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_11 : ~halts (TM_from_str "1RB0RA_1RC1RB_0LD0LG_1RF0LE_---1LF_1LD1RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_0RD0RG_1LF0RE_---1RF_1RD1LA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2059_12 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0RG_1RE0LD_0RF0RA_0LF1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0LG_1LE0RD_0LF0LA_0RF1RD_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_13 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RG_1LE0LE_0LA0LD_1RD0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD0LG_1RE0RE_0RA0RD_1LD0LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_14 : ~halts (TM_from_str "1RB0RB_0LC0RE_---0LD_1LE1LA_0LF1LE_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_---0RD_1RE1RA_0RF1RE_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_15 : ~halts (TM_from_str "1RB0RB_0LC1RA_1LC1LD_1RA1LE_1LD0LF_0LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1RC1RD_1LA1RE_1RD0RF_0RG0RD_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_17 : ~halts (TM_from_str "1RB0RB_1LB1LC_0LD0LG_0RE0LA_1RF0LC_1RC0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_0RD0RG_0LE0RA_1LF0RC_1LC0LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_18 : ~halts (TM_from_str "1RB0RB_1LC0LC_1LD1LB_1RE1LA_1LC0RF_1RG0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1RD1RB_1LE1RA_1RC0LF_1LG0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_19 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RE1LD_0LC0RB_0RA0RF_1RG1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LE1RD_0RC0LB_0LA0LF_1LG1RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_20 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA1RD_0RF1LE_---1LA_0LG1RD_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA1LD_0LF1RE_---1RA_0RG1LD_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_21 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RF0LD_0LE1LC_1LB1LD_1RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LF0RD_0RE1RC_1RB1RD_1LG1LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RB0LD_1RE1LF_1RC0RA_0LG1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LB0RD_1LE1RF_1LC0LA_0RG1RC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2059_24 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA1LD_0RE0LB_1RA1RE_0RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA1RD_0LE0RB_1LA1LE_0LG1LC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
