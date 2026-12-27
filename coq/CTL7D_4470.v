(* CTL7D_4470.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4470) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_00 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0LA_0LE0RF_0LF1LE_0RB1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD0RA_0RE0LF_0RF1RE_0LB1RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_01 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LG1LA_---1RE_0RE1RF_0LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RG1RA_---1LE_0LE1LF_0RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4470_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LB_1RE0LF_0RA1RE_1LC1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RB_1LE0RF_0LA1LE_1RC1RC_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_03 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LC_0RF1LG_1LD1RF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RC_0LF1RG_1RD1LF_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0LE1LA_0LF1LC_1LA---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RC_0RE1RA_0RF1RC_1RA---_1RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_05 : ~halts (TM_from_str "1RB1LB_0LC1LG_0RD1LD_1RE0LA_1RF0RE_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_0LD1RD_1LE0RA_1LF0LE_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_0LE0RD_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_0RE0LD_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_07 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LD0RD_1RF0LE_0RC1LG_---1RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RD0LD_1LF0RE_0LC1RG_---1LC_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_08 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_1RB1LF_0LA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_1LB1RF_0RA1RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_09 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_0RF0LE_0LA1LE_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_0LF0RE_0RA1RE_1LG1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_10 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0LA_0LE1RG_1RF---_0RF0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0RA_0RE1LG_1LF---_0LF0LG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LB1RD_0RE1RC_1LA1RB_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1RB1LD_0LE1LC_1RA1LB_1RG0RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4470_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1LD_0LE1RA_1RF0LC_1RB---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1RD_0RE1LA_1LF0RC_1LB---_0LA0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4470_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_1LE---_0LC1RB_1LD0RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0RD_1RE---_0RC1LB_1RD0LG_1LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD---_1RA0LF_0RB1LD_1LA0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD---_1LA0RF_0LB1RD_1RA0RA_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_15 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF1LA_0RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF1RA_0LC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_16 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF1LA_1RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF1RA_1LB1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_17 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_0RE1RC_1LA0LB_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_0LE1LC_1RA0RB_1LD0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_18 : ~halts (TM_from_str "1RB1RA_0RC0LF_0RD0RG_0LE1LF_1LF---_0LA1LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_0LD0LG_0RE1RF_1RF---_0RA1RD_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4470_19 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LD_0RB0LC_1RG1LF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RD_0LB0RC_1LG1RF_0LG0RF_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_20 : ~halts (TM_from_str "1RB1RC_1LA1RA_0RG0RD_1LE1RB_0LF0LC_0LC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LA_0LG0LD_1RE1LB_0RF0RC_0RC0RE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_21 : ~halts (TM_from_str "1RB1RF_0LC0RG_0RF1LD_0LE1LB_0RF1LC_1LE1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0LF1RD_0RE1RB_0LF1RC_1RE1LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_22 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LA_1LA0LE_0LD0LC_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RA_1RA0RE_0RD0RC_1LG---_0LB1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4470_23 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD1RC_1LE0LB_---1LB_0LA0LD_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD1LC_1RE0RB_---1RB_0RA0RD_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
