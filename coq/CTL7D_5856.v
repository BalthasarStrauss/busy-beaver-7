(* CTL7D_5856.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5856) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE1LD_1RF---_0RB0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RE1RD_1LF---_0LB0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_01 : ~halts (TM_from_str "1RB1LD_0RC1LA_1RD0RG_0RE0LF_1RF1RE_1LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1LD0LG_0LE0RF_1LF1LE_1RB0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_02 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_---0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1RB1LC_1RC1RE_0RF0RA_---0LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_03 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LG1LD_0RE0LC_0RF1RB_1RA---_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0RG1RD_0LE0RC_0LF1LB_1LA---_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA1LC_1RB0RC_---1RF_1RD0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LA1RC_1LB0LC_---1LF_1LD0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_05 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RG_0LE0LD_1LF0RA_0RE1LD_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LG_0RE0RD_1RF0LA_0LE1RD_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA---_0RF0LE_1RD0LG_1RB1RF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA---_0LF0RE_1LD0RG_1LB1LF_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_07 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA0RE_0LF0LA_0RF---_0LG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA0LE_0RF0RA_0LF---_0RG1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RB_0LA0LB_0RF1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0RA1LB_0RA0RB_0LF1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0LB_1LE0LB_0LF---_0RF1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0RB_1RE0RB_0RF---_0LF1LG_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RE_0LF1LA_1LA0LB_---0LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0LE_0RF1RA_1RA0RB_---0RG_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1LG0LE_0RA1LA_1RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA---_1RG0RE_0LA1RA_1LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA---_1LF0LE_0RF1LA_1RB1RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA---_1RF0RE_0LF1RA_1LB1LA_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LC0LG_---1RA_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RC0RG_---1LA_0RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_14 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC1LG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC1RG_0LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_15 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LF_0RG0LC_1LC1RB_0LD0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RF_0LG0RC_1RC1LB_0RD0LB_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5856_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_1RF1LE_1LD0LE_0LB0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_1LF1RE_1RD0RE_0RB0LA_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_17 : ~halts (TM_from_str "1RB1LE_0LC0LA_1RF1RD_1LA1RC_1LF0LE_0RD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RA_1LF1LD_1RA1LC_1RF0RE_0LD0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_18 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RA_0LA1LG_1RC---_0LC1RC_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LA_0RA1RG_1LC---_0RC1LC_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5856_19 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LB1RA_0RG0LF_0LC0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RA_1RB1LA_0LG0RF_0RC0RE_0RA0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_20 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1LF0LE_0RF0LD_1RC0RA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LG_1RF0RE_0LF0RD_1LC0LA_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5856_21 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LE---_1LG0LA_1LA0LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LF_1RE---_1RG0RA_1RA0RG_1RA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_22 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LB---_1RF0LE_1LF0LG_1RB1RA_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RB---_1LF0RE_1RF0RG_1LB1LA_0LG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5856_23 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0LA_1LA0LC_1RE0RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RB0RA_1RA0RC_1LE0LF_1LG0LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5856_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RG_1RE0LA_1LC0LF_---0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LG_1LE0RA_1RC0RF_---0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
