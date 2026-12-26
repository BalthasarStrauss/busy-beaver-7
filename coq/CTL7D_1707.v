(* CTL7D_1707.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1707) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_1LD0RA_0RE1LG_1RA0LF_1LE0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1RD0LA_0LE1RG_1LA0RF_1RE0RC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_01 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_0RC0RF_0LC0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_0LC0LF_0RC0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1707_02 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0LB_1RA1RD_1RF0RC_1RC0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0RB_1LA1LD_1LF0LC_1LC0LG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1707_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB0RG_0RA1RF_0RG---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB0LG_0LA1LF_0LG---_0LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LF0LD_0LE0LC_1RA0RE_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RF0RD_0RE0RC_1LA0LE_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LD_1LB1LA_1LB1RF_0RE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD1RD_1RB1RA_1RB1LF_0LE1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RD1LD_1RA0LF_1RA0RB_1LD0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LD1RD_1LA0RF_1LA0LB_1RD0RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1707_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1LE0LG_1LA1RF_0RB1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1RE0RG_1RA1LF_0LB1RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_0RA1LG_0LF0LC_1LA---_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_0LA1RG_0RF0RC_1RA---_0LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LD1LB_1RE0LC_0RD1RF_1LC1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RD1RB_1LE0RC_0LD1LF_1RC1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1LD_0RA1LB_1RF0LB_0LG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA1RD_0LA1RB_1LF0RB_0RG1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LD_1LE0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RD_1RE0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD1LC_1RA0LC_0RA1RF_1RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD1RC_1LA0RC_0LA1LF_1LG1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RE0LD_0LB1LD_0RG1RF_1RA---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LE0RD_0RB1RD_0LG1LF_1LA---_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_14 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD1LD_1RA0LF_1RA0RB_1LD0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD1RD_1LA0RF_1LA0LB_1RD0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA0LD_1LA1LE_0RE0LF_0LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LA0RD_1RA1RE_0LE0RF_0RC0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LG_1RF---_0LB0LD_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RG_1LF---_0RB0RD_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RE1LD_1LA0LE_0RF0LB_0LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LE1RD_1RA0RE_0LF0RB_0RD0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0LE1LG_1LF0RA_1RA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0RE1RG_1RF0LA_1LA---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_1LF0RF_1LG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_1RF0LF_1RG0LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1707_20 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0LC_1LE0RF_1RD0LG_---0RA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1RD0RC_1RE0LF_1LD0RG_---0LA_0RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LB_0RA1LF_1LF1RG_0LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RB_0LA1RF_1RF1LG_0RC0RC_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_1RD0RE_1RA0LB_---0LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD1RB_1LD0LE_1LA0RB_---0RG_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1707_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1RC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1LC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1707_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LB_0RF0LA_1RE0RC_0LF1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD0RB_0LF0RA_1LE0LC_0RF1LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
