(* CTL7D_6216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6216_00 : ~halts (TM_from_str "1RB0RG_0RC1LA_0RD1LG_1LE0RF_0LE1RF_1RC---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0LD1RG_1RE0LF_0RE1LF_1LC---_1RG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_0RB0LF_1RA1RE_---0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1LE0RD_0LB0RF_1LA1LE_---0RG_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1LC0LF_1RA1RE_---0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1LE0RD_1RC0RF_1LA1LE_---0RG_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_03 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RD0RC_1LE0LE_1LF1RA_0LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LD0LC_1RE0RE_1RF1LA_0RB0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_04 : ~halts (TM_from_str "1RB1LB_1RC0RE_1LD1LA_0LD1RA_0RB0RF_0RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1RD1RA_0RD1LA_0LB0LF_0LG0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LF_1RE---_0LE1RA_1LF0LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RF_1LE---_0RE1LA_1RF0RG_0LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD---_0LE0LD_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD---_0RE0RD_0LE1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_07 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RB1LD_0LE0RB_0LG1LF_1RG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LC_1LB1RD_0RE0LB_0RG1RF_1LG---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1RA0LE_1LA1LF_1RF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_1LA0RE_1RA1RF_1LF1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_09 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA1RG_0RE0LB_1RF0RF_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA1LG_0LE0RB_1LF0LF_0RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_11 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_1RE1LF_0LD1RG_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_---0RD_1LE1RF_0RD1LG_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_0LD1RA_0RF0RB_0RC1LG_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_0RD1LA_0LF0LB_0LC1RG_1LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_13 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD1LF_0LD1RA_0RC0RE_1LB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD1RF_0RD1LA_0LC0LE_1RB1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_14 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0LD_0LD1RA_0RF0RE_0RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0RD_0RD1LA_0LF0LE_0LG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RC_0RF1LA_0LA0LD_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LC_0LF1RA_0RA0RD_1LG0LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_16 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_0RE0RG_1LA1RC_1LD0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LE_0LE0LG_1RA1LC_1RD0RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_17 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1LF0RF_0RB0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1RF0LF_0LB0LG_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_18 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0RD_1LA1LE_0LF---_1LG0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LF0LD_1RA1RE_0RF---_1RG0LC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA1RA_1RB0RF_0RD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA1LA_1LB0LF_0LD0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_20 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RD0RB_1LF1RB_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0LD0LB_1RF1LB_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6216_21 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD1RG_1RF0LE_1RG1RD_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD1LG_1LF0RE_1LG1LD_0LB0LF_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_22 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1LF_0LD1RA_0RB1RF_0LA---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1RF_0RD1LA_0LB1LF_0RA---_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6216_23 : ~halts (TM_from_str "1RB1LG_0RC1LE_1LD---_0LD1RA_0RF0RE_1RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1RD---_0RD1LA_0LF0LE_1LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6216_24 : ~halts (TM_from_str "1RB1LG_1LB0RC_1RD1RC_1LE1LA_0RC0LF_0LA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0LC_1LD1LC_1RE1RA_0LC0RF_0RA0RE_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
