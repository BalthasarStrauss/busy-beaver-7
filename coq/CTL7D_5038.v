(* CTL7D_5038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE1LG_1RF---_1LB0RA_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1RE1RG_1LF---_1RB0LA_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LD1RA_1RF1LE_1RB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RD1LA_1LF1RE_1LB1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE1LD_1LC0LC_0LG1RF_0RE0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE1RD_1RC0RC_0RG1LF_0LE0LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_---0LD_0LE1LF_1RF1LA_0RA0LG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---0RD_0RE1RF_1LF1RA_0LA0RG_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_04 : ~halts (TM_from_str "1RB1LA_1RC0LC_0RD0RF_1LD0LE_1RG0LF_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0LD0LF_1RD0RE_1LG0RF_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_05 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LD0RE_0LA1LD_1RF0LA_0RA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RD0LE_0RA1RD_1LF0RA_0LA1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0LA_1LA0RG_---1LF_1RD1LB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0RA_1RA0LG_---1RF_1LD1RB_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LG_1RE1RG_1RF1LE_0LA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RG_1LE1LG_1LF1RE_0RA0LB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_08 : ~halts (TM_from_str "1RB1LA_1RC0RC_0LA1RD_0RE0LF_1LC1LA_0LG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0RA1LD_0LE0RF_1RC1RA_0RG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_09 : ~halts (TM_from_str "1RB1LA_1RC0RC_0LA1RD_0RE0LF_1LC1LA_1LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_0RA1LD_0LE0RF_1RC1RA_1RG1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_10 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1LC_0RE0LC_1RG1RA_0RD1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1RC_0LE0RC_1LG1LA_0LD1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD---_1LD0LE_1LF1RD_1RA1LE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD---_1RD0RE_1RF1LD_1LA1RE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_12 : ~halts (TM_from_str "1RB1LA_1RC1LB_0RD0LF_1RE0LB_0LA1RG_0RD1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_0LD0RF_1LE0RB_0RA1LG_0LD1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0RC_1LE1RD_1LF0LE_0LA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0LC_1RE1LD_1RF0RE_0RA1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_14 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LC_1LE0RC_1RF1RE_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1LD1RC_1RE0LC_1LF1LE_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_15 : ~halts (TM_from_str "1RB1LB_0LC0RB_0RA1LD_1LE0LG_0LF0LA_1RA0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LB_0LA1RD_1RE0RG_0RF0RA_1LA0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_16 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0LA_0LE1RG_1LB1LE_1RD1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0RA_0RE1LG_1RB1RE_1LD1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5038_17 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LE_1LA1RF_1LC0LE_1RA---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0RE_1RA1LF_1RC0RE_1LA---_1RB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_18 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RG1RE_0RF0RB_---1RD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LG1LE_0LF0LB_---1LD_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_19 : ~halts (TM_from_str "1RB1LB_1LC0LC_1LD1LB_1RE0RF_1LA1RD_0RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_1RD1RB_1LE0LF_1RA1LD_0LG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_20 : ~halts (TM_from_str "1RB1LB_1LC0LE_0LE0LD_0LB0RB_0RF1RD_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_0RE0RD_0RB0LB_0LF1LD_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LA0RA_1RG0LE_1LF---_0LD1LE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RA0LA_1LG0RE_1RF---_0RD1RE_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5038_22 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_0RA1LD_0RF1RG_1LF0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE0RD_0LA1RD_0LF1LG_1RF0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5038_23 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5038_24 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_1LA1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_1RA1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
