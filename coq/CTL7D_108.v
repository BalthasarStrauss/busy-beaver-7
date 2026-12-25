(* CTL7D_108.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 108) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LC0LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RC0RF_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LC0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RC0RF_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LG0LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RG0RD_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE1LD_0LC0RG_0RA---_0LG0LF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE1RD_0RC0LG_0LA---_0RG0RF_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LE0LD_1RA0RG_1LA1LE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RE0RD_1LA0LG_1RA1RE_1RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LC_1RA0LD_---1RF_1RG1RF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RC_1LA0RD_---1LF_1LG1LF_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_0RA1LC_1RA0LF_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_0LA1RC_1LA0RF_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_07 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_0RB1LC_1RA0LF_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_0LB1RC_1LA0RF_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_08 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG0LD_1RE0LC_1RB---_1RA0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RG0RD_1LE0RC_1LB---_1LA0LD_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE0LD_1LE0LC_1RE1LA_---0LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0LE0RD_1RE0RC_1LE1RA_---0RB_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_108_10 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA0LD_0LC1RE_0LB1RG_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA0RD_0RC1LE_0RB1LG_---0LG_0LE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RB0LD_0LE0LC_1RE0RA_---0LG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LB0RD_0RE0RC_1LE0LA_---0RG_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_12 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RD0LB_1LA1RC_0LC1RA_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0LD0RB_1RA1LC_0RC1LA_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE1RD_1RG0RC_0LF0LE_1RD1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE1LD_1LG0LC_0RF0RE_1LD1RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_14 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD1LC_1LE0LC_1RA---_0LF1RA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD1RC_1RE0RC_1LA---_0RF1LA_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_15 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE0LD_0LB0RB_0RA---_1LG1RA_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE0RD_0RB0LB_0LA---_1RG1LA_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_16 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA0LD_1LE0LE_0LB1RA_0RE---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LA0RD_1RE0RE_0RB1LA_0LE---_0RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1RD_1LF0LE_1RG1RD_1LE0LD_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1LD_1RF0RE_1LG1LD_1RE0RD_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_1RE0LA_1RF1RD_0LG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_1LE0RA_1LF1LD_0RG0LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_0RE1LC_1LA0RC_1RD1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_0LE1RC_1RA0LC_1LD1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LE0LD_1RE0LA_1RF1LG_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0RE0RD_1LE0RA_1LF1RG_1RD1LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_21 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG0RB_0RE---_1RF0RC_0LC0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RG0LB_0LE---_1LF0LC_0RC0RB_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_22 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG0RB_0RE---_1RF0RC_0LC0LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RG0LB_0LE---_1LF0LC_0RC0RB_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_23 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LG0RB_0RE---_1RF0RC_1LG0LB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RG0LB_0LE---_1LF0LC_1RG0RB_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LC_1RD0LB_1LA---_0RG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RC_1LD0RB_1RA---_0LG1LF_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
