(* CTL7D_5353.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5353) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LE_1RB1LC_1RA1LE_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RE_1LB1RC_1LA1RE_---0LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_0LF0LB_0RC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_0RF0RB_0LC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RC0LE_1LF0LB_1RB---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LC0RE_1RF0RB_1LB---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RE0LE_1LF0LB_1RB---_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LE0RE_1RF0RB_1LB---_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_1LF0LE_0LD0LB_0RC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_1RF0RE_0RD0RB_0LC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1LG_0LE0LC_---1LA_0RG0RB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD1RG_0RE0RC_---1RA_0LG0LB_0RA1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_06 : ~halts (TM_from_str "1RB0LE_0LC---_1LC1LD_1RE0LD_0RG1RF_1RA0RE_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RC1RD_1LE0RD_0LG1LF_1LA0LE_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_07 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LD0LD_1RE0LA_0RF1RG_1LA---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_1RD0RD_1LE0RA_0LF1LG_1RA---_0LB1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_08 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RD1LC_0RF1RE_1LD1LA_---0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RB_1LD1RC_0LF1LE_1RD1RA_---0LG_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RF_1LE1RE_1LA1LE_---1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LF_1RE1LE_1RA1RE_---1LG_1LB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1LE_0RE1LA_1LD1LB_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1RE_0LE1RA_1RD1RB_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1LE_1LA1LE_---0RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1RE_1RA1RE_---0LG_0LD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1LE_1LA1LE_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1RE_1RA1RE_---0LG_1RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LE1LE_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RE1RE_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LE1RE_1LA1LE_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RE1LE_1RA1RE_---0LG_1RA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RG0RD_---1RE_1LF1RC_1LB1LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LG0LD_---1LE_1RF1LC_1RB1RA_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5353_17 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE1LD_0RA1RA_0LF0LA_1RD1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE1RD_0LA1LA_0RF0RA_1LD1RC_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5353_18 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_1LC0RA_---0LF_1RC1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA0RD_1RC0LA_---0RF_1LC1RD_1RF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_19 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RA1RD_1RF0RB_0LD1LE_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LA1LD_1LF0LB_0RD1RE_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_20 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RG1RD_1LA1LE_1RF0LD_---0RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LG1LD_1RA1RE_1LF0RD_---0LC_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_21 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_0RB0LA_1LF0RD_0LG1LF_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LE_0LB0RA_1RF0LD_0RG1RF_0RD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5353_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LB_1RA0LC_1RG1LF_1LG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RB_1LA0RC_1LG1RF_1RG1LD_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5353_23 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RF_0RE0LB_1LD1LB_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LF_0LE0RB_1RD1RB_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5353_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RF_1RE---_0LA1LE_1LA1RF_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0LF_1LE---_0RA1RE_1RA1LF_0LC0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
