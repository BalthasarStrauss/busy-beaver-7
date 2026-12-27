(* CTL7D_4083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4083) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_00 : ~halts (TM_from_str "1RB0LG_1RC---_0LD1LC_1RE0RD_0RF1LA_1LB0RC_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0RD1RC_1LE0LD_0LF1RA_1RB0LC_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_1RD0RA_1LE1LE_1RF0LE_1LD0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1LD0LA_1RE1RE_1LF0RE_1RD0RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LC_1RE1RD_0RF0LC_1RG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RC_1LE1LD_0LF0RC_1LG---_1RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4083_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RF_1LC1LE_1LA0LB_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LF_1RC1RE_1RA0RB_---1LG_1LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4083_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD0RB_0RE1RG_1LF0RE_0LA---_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD0LB_0LE1LG_1RF0LE_0RA---_1RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LA_1RE0LD_0LC---_1LG1RF_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RA_1LE0RD_0RC---_1RG1LF_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_06 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RE_1LG0LC_1RF---_0RA1RD_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LE_1RG0RC_1LF---_0LA1LD_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_07 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD1RA_1LE0RC_1RA0RF_0LE1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD1LA_1RE0LC_1LA0LF_0RE1RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD0RE_1LB1LC_1RF1RC_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD0LE_1RB1RC_1LF1LC_---1LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RD_0RF1LE_0RF0LB_0LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LD_0LF1RE_0LF0RB_0RF0RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_10 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---1LE_1LD1LF_0RB0RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---1RE_1RD1RF_0LB0LD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_11 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0LG0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0RG0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_12 : ~halts (TM_from_str "1RB0LG_1RC1RC_1LD0RF_0LA1LE_1RA1LD_1RC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_1RD0LF_0RA1RE_1LA1RD_1LC1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_13 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1LA0RE_1LC1RA_0RE0RD_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_1RA0LE_1RC1LA_0LE0LD_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_14 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1LA0RE_1LC1RA_0RE0RD_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_1RA0LE_1RC1LA_0LE0LD_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_15 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1RD_0RG1RE_0RF---_1LF1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD1LD_0LG1LE_0LF---_1RF1LA_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_16 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LC_1LB---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RC_1RB---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1LC1RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1RC1LA_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_18 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RA0LD_0RE1LC_1LB1RA_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1LA0RD_0LE1RC_1RB1LA_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4083_19 : ~halts (TM_from_str "1RB0RA_0LC1RE_1RG0RD_1RE---_1LF0RA_0LB0LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1LG0LD_1LE---_1RF0LA_0RB0RF_1LC0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_20 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1LG_1LE---_1LB0LF_0LB0LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1RG_1RE---_1RB0RF_0RB0RF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_21 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1RA0LE_0LB0RF_1RG0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0RD0RB_1LA0RE_0RB0LF_1LG0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LC0LC_1RF0RC_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RC0RC_1LF0LC_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_23 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC1LE_1LF0LG_0LB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC1RE_1RF0RG_0RB0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4083_24 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD1LB_0LE0LG_1RF0LC_0RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD1RB_0RE0RG_1LF0RC_0LA1LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
