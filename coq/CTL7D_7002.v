(* CTL7D_7002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7002) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_00 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_0RE1RF_1LC1RF_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_0LE1LF_1RC1LF_0LG1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7002_01 : ~halts (TM_from_str "1RB0LC_1LA0LC_0LD1LG_1RE---_0RE1RF_1LC0LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RC_0RD1RG_1LE---_0LE1LF_1RC0RB_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7002_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0RF_1RE0RA_0LA0RG_1LE1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0LF_1LE0LA_0RA0LG_1RE1LB_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_03 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1LC_0RD1RE_0RB1RF_0RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA1RC_0LD1LE_0LB1LF_0LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_04 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1LC_0RG1RE_0RB1RF_0RC1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA1RC_0LG1LE_0LB1LF_0LC1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0RB1LC_0LA0RF_0RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0LB1RC_0RA0LF_0LG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1RD_0LA1LE_0RG1LA_0LC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1LD_0RA1RE_0LG1RA_0RC1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LF1LA_1LE0RE_0LC0LG_1RF0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RF1RA_1RE0LE_0RC0RG_1LF0LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_08 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RB0LE_1RC1LC_0RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LB0RE_1LC1RC_0LA0LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RF_1LA1LE_0RA0RF_1RA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD1LF_1RA1RE_0LA0LF_1LA1LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7002_10 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1LD0LF_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1RD0RF_1RG---_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD0LE_1LD1LA_0LF0LF_1RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD0RE_1RD1RA_0RF0RF_1LG1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1LA_1LD0RB_0LE1LF_0LG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA1RA_1RD0LB_0RE1RF_0RG0RF_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7002_13 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1RE_1LA1RB_0LA0RF_1RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD1LE_1RA1LB_0RA0LF_1LD0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LC_1LE0LF_1RA1LC_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RC_1RE0RF_1LA1RC_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_15 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LA1LD_1RE1LE_---0RF_1LC0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1RA1RD_1LE1RE_---0LF_1RC0LG_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_16 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_1LA1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_1RA1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_17 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1LC_1LE0RG_1RG1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1RC_1RE0LG_1LG1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_18 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RC0RD_1LE0LG_0LE1LA_1LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LC0LD_1RE0RG_0RE1RA_1RG0RA_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7002_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1RG_0LA---_0LE0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LC_1RE1LG_0RA---_0RE0RG_1RA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_20 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LB1RC_1RE1LA_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_1RB1LC_1LE1RA_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_21 : ~halts (TM_from_str "1RB0LG_0RC0LE_0LD0RG_1LE0LG_0RF0LC_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_0RD0LG_1RE0RG_0LF0RC_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_22 : ~halts (TM_from_str "1RB0LG_1LC0LE_1LB1LD_1RE1LG_1LA0RF_1RC0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1RB1RD_1LE1RG_1RA0LF_1LC0LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LD_0RE1LA_0RB1LA_0LC1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RD_0LE1RA_0LB1RA_0RC1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7002_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LD_0RE1LA_0RB1RC_0LC1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD1RD_0LE1RA_0LB1LC_0RC1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
