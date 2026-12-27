(* CTL7D_4585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_0RA1LE_1LF0LC_1LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RA0RD_0LA1RE_1RF0RC_1RC0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_01 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LF1LD_1LA0LC_0LC0RB_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RF1RD_1RA0RC_0RC0LB_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_0RF1RG_0LA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RF_0LF1LG_0RA0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_0LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_0RG0RB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_05 : ~halts (TM_from_str "1RB0RE_1RC1RB_1RD0RG_0RE1LF_1LD1RE_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1LD0LG_0LE1RF_1RD1LE_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_06 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RB0LC_1LE1LD_1RA1RE_0LD1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0LB0RC_1RE1RD_1LA1LE_0RD1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG1RD_1LE1RD_0RD1LF_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LG1LD_1RE1LD_0LD1RF_1RB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4585_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1LF0LA_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1RF0RA_1RC0RG_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_09 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LE0RD_1LA1RD_1RF0RC_---1RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RE0LD_1RA1LD_1LF0LC_---1LG_1RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0RD_1LA1RD_---1RF_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LE0LD_1RA1LD_---1LF_1LG1LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_11 : ~halts (TM_from_str "1RB1LB_1RC1LD_1RD1RF_0RE0LA_1LA1RE_0RG1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1LD1LF_0LE0RA_1RA1LE_0LG1LD_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4585_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LF0LD_1RA0LC_0RB0RG_0RE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RF0RD_1LA0RC_0LB0LG_0LE0RA_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4585_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LA0LD_1LF0RF_1RC0RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_1RA0RD_1RF0LF_1LC0LA_1LF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_14 : ~halts (TM_from_str "1RB1LF_0LC0RF_---1RD_1RE1LD_0LF0RB_1RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_---1LD_1LE1RD_0RF0LB_1LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_15 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RE_1LC1LA_0LE1RF_0RG0RF_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LE_1RC1RA_0RE1LF_0LG0LF_1RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_16 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RC1LD_0LB1LE_1RA1RF_0RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LC1RD_0RB1RE_1LA1LF_0LG0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_17 : ~halts (TM_from_str "1RB1LG_0LC1LB_0LA1LD_0RE0LF_0RB1RF_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_0RA1RD_0LE0RF_0LB1LF_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4585_18 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RE_0LD1RC_0RB1RF_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD1LE_0RD1LC_0LB1LF_1RG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_19 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RD1LB_0RE1RD_1LB1RB_0LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0LD1RB_0LE1LD_1RB1LB_0RA0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_20 : ~halts (TM_from_str "1RB1RA_0LC1RG_0LE1RD_1LE0RD_1LC1LF_1RA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_0RE1LD_1RE0LD_1RC1RF_1LA1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_21 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RA0RD_1LE1RD_1LC1LF_0RD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1LA0LD_1RE1LD_1RC1RF_0LD0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_22 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1RC1LE_0RA0LB_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_1LC1RE_0LA0RB_1LE0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG1LD_0LE0LC_1LF1LB_0RA---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG1RD_0RE0RC_1RF1RB_0LA---_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4585_24 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_0RE0LD_1RA1RF_1LD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_0LE0RD_1LA1LF_1RD1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
