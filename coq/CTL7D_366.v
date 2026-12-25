(* CTL7D_366.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 366) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0RF_1LE0LF_1LC---_1LA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0LF_1RE0RF_1RC---_1RA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1LF0RE_1RF0LF_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RC1RA_1RF0LE_1LF0RF_0LB1LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_02 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0RA_1LE1RE_1LF0LD_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD0LA_1RE1LE_1RF0RD_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_03 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0RG_1LA0LD_---1RG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0LG_1RA0RD_---1LG_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD1LA_1LE0RE_0LF0LC_1RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD1RA_1RE0LE_0RF0RC_1LE0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_05 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LF1LD_0LE0LA_1RA---_1LB1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_1RF1RD_0RE0RA_1LA---_1RB1LG_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RE0RE_0LF0RF_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_0LE0LE_0RF0LF_1LA1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---0RE_0RF1RC_1LF1RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---0LE_0LF1LC_1RF1LA_0RD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_---0LD_1LA1LB_1RF0LG_1RB0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---0RD_1RA1RB_1LF0RG_1LB0LE_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0LE_0RF1RG_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0RE_0LF1LG_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RG0LD_1LA0LG_1RF---_0RA1LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LG0RD_1RA0RG_1LF---_0LA1RG_1LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_11 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD0LB_0RE0LE_0RF1RC_1RA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LD0RB_0LE0RE_0LF1LC_1LA1RB_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_366_12 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_0RE0RB_1RE1RF_0RB1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_0LE0LB_1LE1LF_0LB1LG_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_13 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_1RC0LE_1RE1RF_0RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_1LC0RE_1LE1LF_0LG0LC_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_14 : ~halts (TM_from_str "1RB0LA_1LC1RC_1LF1RD_---0RE_0RF1RA_1LG1RF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_1RF1LD_---0LE_0LF1LA_1RG1LF_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_15 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD1LA_0RE0RC_1RF0RG_1RA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RD1RA_0LE0LC_1LF0LG_1LA0LB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_16 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LB0RC_1RF1RG_1RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RB0LC_1LF1LG_1LA1RC_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_17 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LD1LC_1RA0RE_1LG0RF_0LD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RD1RC_1LA0LE_1RG0LF_0RD1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_18 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB0LG_0RA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB0RG_0LA0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_19 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LG1LD_1LA1LD_1RF0RB_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RG1RD_1RA1RD_1LF0LB_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_20 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LB_1LE0LF_1LA0LE_0RG0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RB_1RE0RF_1RA0RE_0LG0LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_21 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_22 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD0LC_0LE0LD_1RE0RF_1LC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD0RC_0RE0RD_1LE0LF_1RC1LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_366_23 : ~halts (TM_from_str "1RB0LA_1LC1RG_1LD0LC_0RE1LE_---0LF_1RF0RA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1RD0RC_0LE1RE_---0RF_1LF0LA_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_366_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LA_1RE1LF_1RF0RG_1LA1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RA_1LE1RF_1LF0LG_1RA1LF_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
