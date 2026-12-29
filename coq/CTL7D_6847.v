(* CTL7D_6847.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6847) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_00 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD0LE_1RE1RF_1LC1LA_1RA---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD0RE_1LE1LF_1RC1RA_1LA---_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LA_0LE---_1RF1LB_1RA1LF_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RA_0RE---_1LF1RB_1LA1RF_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD---_1LE0LB_1RA0LF_1RD1LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD---_1RE0RB_1LA0RF_1LD1RG_0RE0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RB_1LE0RA_1LF0LD_1RD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0LB_1RE0LA_1RF0RD_1LD0RE_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1RE0RG_1LF0LF_0LB1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0LD---_1LE0LG_1RF0RF_0RB1RF_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_05 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1RF_1LE0LB_1RA1LC_0RB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD1LF_1RE0RB_1LA1RC_0LB1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_0RG0RC_1LF1LF_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_0LG0LC_1RF1RF_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LD_1RA1LE_0RC1RF_---1LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RD_1LA1RE_0LC1LF_---1RA_0LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LF_1RA1LB_0RF1LC_1RB1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RF_1LA1RB_0LF1RC_1LB1RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_0RD1RE_1LB1LG_1LE0LB_0RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0LD1LE_1RB1RG_1RE0RB_0LA---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LE_0RG0RE_1LD1LF_1LC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RE_0LG0LE_1RD1RF_1RC0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RE_1RE1LC_1LE0LB_0RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0LE_1LE1RC_1RE0RB_0LA---_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_12 : ~halts (TM_from_str "1RB1LA_0LA0LC_0RD1RC_0RE0LB_1LE1LF_1RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_0LD1LC_0LE0RB_1RE1RF_1LC1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD0LB_1LD1LE_1RF1LG_0RC1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_0LD0RB_1RD1RE_1LF1RG_0LC1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LC1LD_1RE0LG_0LA1RF_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RC1RD_1LE0RG_0RA1LF_0LB1LF_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_15 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LC1LD_1RE1LG_0LA1RF_0RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RC1RD_1LE1RG_0RA1LF_0LB1LF_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6847_16 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LC1LD_1LE1LB_0RF---_0LA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1RC1RD_1RE1RB_0LF---_0RA1LG_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_17 : ~halts (TM_from_str "1RB1LA_0RC0LG_0LD1RC_0RE1RA_1LE1LF_1RC1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_0RD1LC_0LE1LA_1RE1RF_1LC1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_18 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LD1LE_1LB0RD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RD1RE_1RB0LD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_19 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_1RC1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_1LC1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_20 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RC_1LE0LA_1RA1LF_0LG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LC_1RE0RA_1LA1RF_0RG0RD_---1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_21 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD1RC_1LA0LA_---1RF_1RG0LD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD1LC_1RA0RA_---1LF_1LG0RD_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6847_22 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LD0LB_1RD0LB_0RA0RF_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_0RD0RB_1LD0RB_0LA0LF_0LG1LE_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_23 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1LE0RB_1RF0LC_0RA1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_0RE0RD_1RE0LB_1LF0RC_0LA1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6847_24 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA---_0RE0LC_1LE1LF_1RG1LB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA---_0LE0RC_1RE1RF_1LG1RB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
