(* CTL7D_6852.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6852) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6852_00 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RG1RD_1RE1RA_1LA0LD_0RC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_1LG1LD_1LE1LA_1RA0RD_0LC0RE_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LE1RB_0RF0LC_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0RE1LB_0LF0RC_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_02 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_---1RE_0RA1RG_0RD1RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_---1LE_0LA1LG_0LD1LE_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6852_03 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_04 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD1LG_0LE1LD_1RA---_1LF0LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD1RG_0RE1RD_1LA---_1RF0RD_1LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_05 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1RA0RC_0RC1RD_1LG1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_1LA0LC_0LC1LD_1RG1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_06 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1RE_1RA0RC_1LE1RD_1RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1LE_1LA0LC_1RE1LD_1LA1RG_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_0RD0LD_0LE0RA_1LA0LG_0RE1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0LD0RD_0RE0LA_1RA0RG_0LE1RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LG_0LE0RE_1LB0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RG_0RE0LE_1RB0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6852_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1LE_1LA0LC_1LD0RB_0LG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1RE_1RA0RC_1RD0LB_0RG---_1RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_11 : ~halts (TM_from_str "1RB1LF_1RC1LC_0LD0RE_---1LE_1RA1LB_1LG1RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0RD0LE_---1RE_1LA1RB_1RG1LG_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_12 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LC0LD_0LE1LD_1RF---_1RG0RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1RC0RD_0RE1RD_1LF---_1LG0LF_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LA_1LE1LD_1RF0LC_1RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RA_1RE1RD_1LF0RC_1LF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_14 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1RC_0LE0RB_0LA0LF_1LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1LC_0RE0LB_0RA0RF_1RE1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_15 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RG_0LD1LB_---0LA_0LB0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LG_0RD1RB_---0RA_0RB0RF_0LG0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_16 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LD---_1LA1LE_1LD0RB_0RG0RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RD---_1RA1RE_1RD0LB_0LG0LB_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LD---_1LA1LE_1LD1RA_0RG0RB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RD---_1RA1RE_1RD1LA_0LG0LB_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_18 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD---_1LE0RB_1LA1LD_0LG0RB_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD---_1RE0LB_1RA1RD_0RG0LB_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6852_19 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LE0RD_1LB0RC_1RD0LF_1RD0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RE0LD_1RB0LC_1LD0RF_1LD0RF_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_20 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LF0RD_1LE0RC_0RB0LA_1RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1RF0LD_1RE0LC_0LB0RA_1LD0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_21 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LF0RE_1RC1RD_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RF0LE_1LC1LD_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_22 : ~halts (TM_from_str "1RB1LG_1LC1LB_1LD0LB_0RE---_0RA1RF_0RB1RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1RD0RB_0LE---_0LA1LF_0LB1LG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_23 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LC1LD_1RB1RF_0RE0RB_---0LA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RC1RD_1LB1LF_0LE0LB_---0RA_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6852_24 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1LB_1RE0LB_1LF0RC_1RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1RB_1LE0RB_1RF0LC_1LC0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
