(* CTL7D_6206.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6206) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RE1RD_0RB0LG_0LF---_0LD1LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LE1LD_0LB0RG_0RF---_0RD1RD_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6206_01 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD1LG_1LE1RF_0LE1RF_1RC---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD1RG_1RE1LF_0RE1LF_1LC---_1RB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6206_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD---_0RE1LA_1LF1RC_0LF1RE_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD---_0LE1RA_1RF1LC_0RF1LE_0LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE1RD_0RF1LE_1LD0LD_0RB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LE1LD_0LF1RE_1RD0RD_0LB1LF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RF_0LA1LE_1LD0LF_0RB1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LF_0RA1RE_1RD0RF_0LB1LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6206_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1LG_1LE1RF_0LE1RC_0LA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_0LD1RG_1RE1LF_0RE1LC_0RA0LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_06 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_1RA1LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_1LA1RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_0RE0LD_1RC0RD_1LG0LF_1RD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_0LE0RD_1LC0LD_1RG0RF_1LD0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_08 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1RA0LE_1LA1LF_1RF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1LA0RE_1RA1RF_1LF1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_09 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD---_0RA0LE_0LE1RA_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD---_0LA0RE_0RE1LA_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_0RB0LE_1LA0LF_1RF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LB_0LB0RE_1RA0RF_1LF1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_11 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LC1RA_0RF0LC_0RD0RE_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RC1LA_0LF0RC_0LD0LE_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6206_12 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD---_0LA0RG_0LE1RA_1LF0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD---_0RA0LG_0RE1LA_1RF0LD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_14 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_15 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LE_1RD1RE_1RA0LC_0RB0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_16 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RF_1LD0LE_0LE1RA_1LE---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD1LF_1RD0RE_0RE1LA_1RE---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_17 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0LF_1LE0RB_1LC0LE_0RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD0RF_1RE0LB_1RC0RE_0LA0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_18 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1RE_---1LE_1RB0LF_0LB1LA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD1LE_---1RE_1LB0RF_0RB1RA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_19 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RC_1LD1RE_1LF0LE_1RG0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LC_1RD1LE_1RF0RE_1LG0LA_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_20 : ~halts (TM_from_str "1RB1RA_1LC1LD_---1LD_1LE1LF_1RE0RA_0RE0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_---1RD_1RE1RF_1LE0LA_0LE0RG_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_21 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1RE1LE_0RA0LB_0RG0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1LE1RE_0LA0RB_0LG0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_22 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_1LE1LD_---1LF_1LG0LA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_1RE1RD_---1RF_1RG0RA_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_23 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RE1LF_0LC1RA_0RF0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LE1RF_0RC1LA_0LF0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6206_24 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RE1LF_0LC1RA_0RF1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LE1RF_0RC1LA_0LF1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
