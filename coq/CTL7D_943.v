(* CTL7D_943.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 943) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_00 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_0RE1LE_0LF---_1LA0LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_0LE1RE_0RF---_1RA0RG_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_01 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_0RE1LE_0LF---_1LA0LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_0LE1RE_0RF---_1RA0RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_02 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD1RF_1RE0LD_1LE0LA_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_1LD1LF_1LE0RD_1RE0RA_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_943_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LG_1LE0LG_0LD1LF_1LA---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RG_1RE0RG_0RD1RF_1RA---_1RA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0RF_1LE---_0LA0RA_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0LF_1RE---_0RA0LA_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_0RD0LE_1LF1LB_0LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD1RA_0LD0RE_1RF1RB_0RA0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_943_06 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD0LE_1LC1RF_1LC0LE_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD0RE_1RC1LF_1RC0RE_0LA0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_943_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD0LE_1LE1RF_1LC0LE_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD0RE_1RE1LF_1RC0RE_0LA0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_08 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD0LC_1RE0LA_1RF---_1RG0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD0RC_1LE0RA_1LF---_1LG0RG_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_09 : ~halts (TM_from_str "1RB1LC_0RC0RD_0LD1RB_1RE0RG_1LF0LA_0LB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_0RD1LB_1LE0LG_1RF0RA_0RB0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_943_10 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LA_0LE0RF_1RD1RC_1RG0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0RA_0RE0LF_1LD1LC_1LG0RE_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LG_0RE0LF_1RC0LA_1LE---_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0RG_0LE0RF_1LC0RA_1RE---_0LG1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_12 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0RD_1LE1RB_1LF0LG_0RA0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0LD_1RE1LB_1RF0RG_0LA0RE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_13 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA1RG_1LE1RB_0LF0LE_---0LA_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA1LG_1RE1LB_0RF0RE_---0RA_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_14 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LC1LA_0LG0LE_0LF1LE_---1LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RC1RA_0RG0RE_0RF1RE_---1RD_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_15 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LC1LA_0LG0LE_0LF1LE_---1LD_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RC1RA_0RG0RE_0RF1RE_---1RD_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_16 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0RC_1LF1RE_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0LC_1RF1LE_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_17 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LA0LD_1LA1RE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RA0RD_1RA1LE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_18 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LF_1LA0LD_1LA1RE_0LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RF_1RA0RD_1RA1LE_0RA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_19 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1LE1LA_1LF1RA_1RF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RA_1RE1RA_1RF1LA_1LF0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_20 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LC_0LE0LF_1RA0RE_0RB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RC_0RE0RF_1LA0LE_0LB0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_21 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LE_0LE0LF_1LF0RC_1RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RE_0RE0RF_1RF0LC_1LG0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_22 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LF_0LE0LD_1LA1RE_0LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0RF_0RE0RD_1RA1LE_0RG1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_943_23 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1LA_1RE0RA_0RF0LC_0LG1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1RA_1LE0LA_0LF0RC_0RG1LF_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_943_24 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1RC_1LB1LF_0LG0LD_0RG1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1LC_1RB1RF_0RG0RD_0LG1RE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
