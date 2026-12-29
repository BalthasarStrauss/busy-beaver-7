(* CTL7D_6838.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6838) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6838_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RC_1LB0LD_1RA0LE_1RG0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0LC_1RB0RD_1LA0RE_1LG0LF_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1LC_0RE0RB_1RF1LF_0LG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1RC_0LE0LB_1LF1RF_0RG0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1LG_1LE1LD_0RA0LC_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1RG_1RE1RD_0LA0RC_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6838_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0RE1LD_0RA1RA_1RE1LG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0LE1RD_0LA1LA_1LE1RG_0RD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6838_04 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0LA_0RE1LF_1LC1RB_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0RA_0LE1RF_1RC1LB_1LG1RD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_05 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RG_1LD1LE_0LF1LE_0LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_0LD1LG_1RD1RE_0RF1RE_0RA0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_06 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LD0LC_1RE---_0RE1RF_1LA0RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RD0RC_1LE---_0LE1LF_1RA0LE_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_07 : ~halts (TM_from_str "1RB0LG_0LC0LD_---1LA_1LB1RE_1RF1RD_0RD1LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_---1RA_1RB1LE_1LF1LD_0LD1RF_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6838_08 : ~halts (TM_from_str "1RB0LG_0LC0LF_1RE0LD_1RE---_1RF1RG_1LA0RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_1LE0RD_1LE---_1LF1LG_1RA0LE_1RB1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_09 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RE1LD_0LE0LF_1RA0RC_0LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LE1RD_0RE0RF_1LA0LC_0RA0RF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_10 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE0LD_1LC0LG_1RA1LD_0RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE0RD_1RC0RG_1LA1RD_0LA1LB_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0RD_1LB0RC_1RD0LE_0LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RE0LD_1RB0LC_1LD0RE_0RA1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_12 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE0RD_1LB0RC_1RD0LE_0LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RE0LD_1RB0LC_1LD0RE_0RA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_13 : ~halts (TM_from_str "1RB0LG_0LC0RG_1LD1RC_0LF0RE_---0RF_1LA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_1RD1LC_0RF0LE_---0LF_1RA0RF_0LC0RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_14 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LE1LD_1LC---_1RF0RF_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RE1RD_1RC---_1LF0LF_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_15 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RE_1LE0RA_1LC0LF_1RA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1LE_1RE0LA_1RC0RF_1LA0RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6838_16 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD1LA_1RE---_0RE1RF_1LC0LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_0RD1RA_1LE---_0LE1LF_1RC0RB_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_17 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF---_1LC1RG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF---_1RC1LG_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_18 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD0RE_1RF0LD_1LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD0LE_1LF0RD_1RC0LB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_19 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1LE_0RE1RF_0RG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1RE_0LE1LF_0LG---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_20 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1LE_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1RE_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_21 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0LF---_0RG1RF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0RF---_0LG1LF_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_22 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF0LF_0LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF0RF_0RA0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_23 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_0RF1RF_0LA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_0LF1LF_0RA0LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6838_24 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RD1RE_1LD0RF_0LA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LD1LE_1RD0LF_0RA0RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
