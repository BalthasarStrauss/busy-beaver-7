(* CTL7D_2298.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2298) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2298_00 : ~halts (TM_from_str "1RB1LC_0RC0RF_0RD0LG_1LE0LG_0LD1RB_0RC---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_0LD0RG_1RE0RG_0RD1LB_0LC---_1RA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_01 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0RE_1LE0LG_1LA0LF_1LD0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0LE_1RE0RG_1RA0RF_1RD0LF_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_02 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LA_1LE0RB_0RF1RA_---0RD_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RA_1RE0LB_0LF1LA_---0LD_0LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_03 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0LC_1LE0LA_0RF1RG_1RA1RE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0RD0RC_1RE0RA_0LF1LG_1LA1LE_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_04 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD1LA_1RE0LC_1LG1RF_1RE1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD1RA_1LE0RC_1RG1LF_1LE1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_05 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LF_0LA0RB_0RC1RA_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RF_0RA0LB_0LC1LA_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_06 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LA_1RE0LG_1RB0RF_1RE1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RA_1LE0RG_1LB0LF_1LE1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_0RC1RF_1RG0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_0LC1LF_1LG0RC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LF_1LA---_1LA1RE_0LG0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD1RF_1RA---_1RA1LE_0RG0RA_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB0LA_0RE1RF_---0LB_1RA1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0LB0RA_0LE1LF_---0RB_1LA1LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_10 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD0LA_---0LB_0RD1RF_1RA1RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD0RA_---0RB_0LD1LF_1LA1LG_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1RE0LG_1LF0RF_1RE1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1LE0RG_1RF0LF_1LE1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LF_0RA1RB_0RG1RD_1LD1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RF_0LA1LB_0LG1LD_1RD1RC_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LF_0RA1RB_0RG1RD_1RF1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RF_0LA1LB_0LG1LD_1LF1RC_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2298_14 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_1LD1LE_1LB1RB_0RG0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_1RD1RE_1RB1LB_0LG0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_15 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LE_0LC0LD_1RF1LA_1LE1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RE_0RC0RD_1LF1RA_1RE1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_16 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RE0LD_0LB1LG_0LD0RF_0RC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LE0RD_0RB1RG_0RD0LF_0LC1LA_1RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_17 : ~halts (TM_from_str "1RB1LC_1LC1LB_1LG0LD_1LE0LA_1RF1LE_1LB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1RG0RD_1RE0RA_1LF1RE_1RB0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_18 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_19 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_20 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LB---_1LE0RG_1LF0LF_1LA0LE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RB---_1RE0LG_1RF0RF_1RA0RE_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LG_1LE0LF_1RF0LE_1LA1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RG_1RE0RF_1LF0RE_1RA1LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_22 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RA1LC_---0LE_1RF0LF_0RG1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1LA1RC_---0RE_1LF0RF_0LG1RD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_23 : ~halts (TM_from_str "1RB1LD_0LC0LB_0LE1RD_1LB---_1RE0RF_0RA0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_0RE1LD_1RB---_1LE0LF_0LA0LG_1LA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2298_24 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_1LB1LE_0LF0LA_---0LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_1RB1RE_0RF0RA_---0RG_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
