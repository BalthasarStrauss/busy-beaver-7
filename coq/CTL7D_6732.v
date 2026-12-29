(* CTL7D_6732.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6732) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LE0LD_1LE1LD_1RA---_1LF1LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RE0RD_1RE1RD_1LA---_1RF1RC_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LD1LC_1RE1LF_1RA0RE_---1LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RE_0RD1RC_1LE1RF_1LA0LE_---1RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_---1RE_1RF1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_---1LE_1LF1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LD1RE_1RF0RD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RD1LE_1LF0LD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_0LE1RE_1RF0RD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_0RE1LE_1LF0LD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_0RD1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_0LD1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_1LD0RD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_1RD0LD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_07 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1LF1RE_1RF0RD_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1RF1LE_1LF0LD_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_08 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1RE1RE_1LD1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1LE1LE_1RD1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_09 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_1LF1RC_---0LA_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_1RF1LC_---0RA_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6732_10 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0RD_1LE0RC_1LA1LF_0LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0LD_1RE0LC_1RA1RF_0RG0RB_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RE1RA_0RF0RA_0LG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LE1LA_0LF0LA_0RG0LD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_1RB---_1LE0RB_1RC1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1RD_1LB---_1RE0LB_1LC1RG_0RD0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LC1LD_1RB1RA_0RE0RB_---1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RC1RD_1LB1LA_0LE0LB_---1RG_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE1RD_0RD0RB_0LG1LF_0LA---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE1LD_0LD0LB_0RG1RF_0RA---_0RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_15 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RG_1LF1RE_0RD0RB_0RF1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD0LG_1RF1LE_0LD0LB_0LF1RG_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_16 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1RE1RF_1LA1RA_0LG0LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LG_1LE1LF_1RA1LA_0RG0RA_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6732_17 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_0LG1LE_1RF1LF_1LB0RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_0RG1RE_1LF1RF_1RB0LC_0RA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_18 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_1LD1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_1RD1RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_19 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_1LD1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_1RD1RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_20 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LD_0LE0RA_1LA1LG_1LD1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RD_0RE0LA_1RA1RG_1RD1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_21 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RA_1RE0RE_1LB---_1LB1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LA_1LE0LE_1RB---_1RB1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_22 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RB_---0LE_1LF0LB_0RA1LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LB_---0RE_1RF0RB_0LA1RG_1RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6732_23 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0LD_0LE0RE_1LA1LG_---1LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0RD_0RE0LE_1RA1RG_---1RD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6732_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LE_0LA1LE_1RB0LB_1LG---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RE_0RA1RE_1LB0RB_1RG---_1RB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
