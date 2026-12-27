(* CTL7D_3059.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3059) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_0RE0LD_0LC1RF_0RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RC_0LE0RD_0RC1LF_0LA1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1LD_1RE1LA_0LC1LE_---1RC_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_0LA1RD_1LE1RA_0RC1RE_---1LC_0RF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_03 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RD1LB_0RE0RF_0RF1RD_1RA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1LD1RB_0LE0LF_0LF1LD_1LA0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_04 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_0RE1RB_0RF1RE_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_0LE1LB_0LF1LE_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_05 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RE1LD_1LC0LE_1RF0LB_1LE---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LE1RD_1RC0RE_1LF0RB_1RE---_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3059_06 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LF_1LE0RA_1RA0RC_1LE0LF_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RF_1RE0LA_1LA0LC_1RE0RF_0LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LC_1LB0RA_0LB0RF_---1LD_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD0RC_1RB0LA_0RB0LF_---1RD_1LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_08 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_09 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LA_0RE0RG_1RF1RD_1LC---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0RA_0LE0LG_1LF1LD_1RC---_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_10 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LD1RD_1RG1LE_---0LF_0RC0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RD1LD_1LG1RE_---0RF_0LC0RD_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_11 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1LA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1RA_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3059_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RC1LD_1RE1LB_---0RF_0LD1RA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LC1RD_1LE1RB_---0LF_0RD1LA_0RF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0RD_1LE1LC_0LF0LD_1LA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0LD_1RE1RC_0RF0RD_1RA---_0LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1LE1LA_0LF0LB_0RA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1RE1RA_0RF0RB_0LA0LC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_1RE0LC_1RF1RD_1LA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_1LE0RC_1LF1LD_1RA0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1LE0LB_0LF0LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA1RD_1RE0RB_0RF0RG_0LA1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RE0LD_0LB1RF_---1RA_1LB0RD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LE0RD_0RB1LF_---1LA_1RB0LD_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_18 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RD0LB_1RE0RC_1RA1LF_0LE1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LD0RB_1LE0LC_1LA1RF_0RE1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1LE0RE_1LF1LG_1RB0RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_1RE0LE_1RF1RG_1LB0LA_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RA0LD_0LE0LF_1LA0LD_1RC1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LA0RD_0RE0RF_1RA0RD_1LC1RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_1RF1LE_1RB0LF_1LE0LE_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_1LF1RE_1LB0RF_1RE0RE_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3059_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1LB1LE_0LD0LF_0LE---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1RB1RE_0RD0RF_0RE---_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
