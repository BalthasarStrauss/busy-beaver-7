(* CTL7D_5423.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5423) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5423_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD---_0LE0RG_1LF1LE_0LB0LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0LD---_0RE0LG_1RF1RE_0RB0RE_0LF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RA_0LA0RD_0LF1LA_1LB0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LA_0RA0LD_0RF1RA_1RB0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_02 : ~halts (TM_from_str "1RB0LF_0LC1RA_1LE1LD_1LC0LC_0RF0LB_0RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1RE1RD_1RC0RC_0LF0RB_0LG1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA0RD_0RE1RB_1LA0RG_1LE0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA0LD_0LE1LB_1RA0LG_1RE0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_04 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LA0RD_0RE1RB_1LA1RG_1LE0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RA0LD_0LE1LB_1RA1LG_1RE0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_05 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LF0RD_0RE1RB_1LA1RG_1LE0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RF0LD_0LE1LB_1RA1LG_1RE0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_06 : ~halts (TM_from_str "1RB0LF_0RC0RB_0RD0LF_1RE1LE_1LA---_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0LD0RF_1LE1RE_1RA---_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5423_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD0RF_1LD0LE_1LA0LE_0LG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD0LF_1RD0RE_1RA0RE_0RG0LC_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_08 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD0RG_1LC1LE_1LF0LF_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD0LG_1RC1RE_1RF0RF_1RA1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5423_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0RB_0LE0LA_1LA0LB_1LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LD0LB_0RE0RA_1RA0RB_1RG1RD_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_0RB1RE_1RA1RB_0LG1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RC1RA_0LB1LE_1LA1LB_0RG1RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_11 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_1LG1RC_1LA0LD_---1LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_1RG1LC_1RA0RD_---1RE_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5423_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_0RA0RE_1LC0RB_1LG---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA1LD_0LA0LE_1RC0LB_1RG---_0RC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_13 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_1LE0LD_0LF0RE_1RB1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LG_1RE0RD_0RF0LE_1LB1LC_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1RF_1LE1LA_1RC0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1LF_1RE1RA_1LC0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_15 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1LG_1RE0RA_1LA---_1LF0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1RG_1LE0LA_1RA---_1RF0RG_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_0RE---_1LE1LA_0LA1LF_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_0LE---_1RE1RA_0RA1RF_0RD1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RA_1RE1RB_1LF---_0LG1LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LA_1LE1LB_1RF---_0RG1RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_18 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RE_0LG1LC_0RB1RA_1LE1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LE_0RG1RC_0LB1LA_1RE1RF_---1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_19 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RD_1RE1RB_1RF0RG_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LD_1LE1LB_1LF0LG_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_20 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RB_1RE0LG_1LA1LF_0LE0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LB_1LE0RG_1RA1RF_0RE0LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_21 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RE0LD_0LB0RE_1RF1RA_0RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LE0RD_0RB0LE_1LF1LA_0LA0LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5423_22 : ~halts (TM_from_str "1RB0LG_1LC1RB_---1RD_1LB0RE_1RF1RC_1LF1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---1LD_1RB0LE_1LF1LC_1RF1RG_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5423_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD1LB_0LG1RE_0RD0LC_---0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD1RB_0RG1LE_0LD0RC_---0LB_1RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5423_24 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1LC_1RE0LC_---0RF_1RA1RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1RC_1LE0RC_---0LF_1LA1LG_1LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
