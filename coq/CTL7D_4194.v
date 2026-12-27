(* CTL7D_4194.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4194) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_00 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_1RB0LC_0RF---_0RB0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_1LB0RC_0LF---_0LB0RG_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_01 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RD1RC_1RE---_0LF0RG_1RA1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LD1LC_1LE---_0RF0LG_1LA1RF_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_02 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LC_0RF1RE_1LC0RA_0RG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RC_0LF1LE_1RC0LA_0LG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LC_1RE1LB_---1RA_1RG0RD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RC_1LE1RB_---1LA_1LG0LD_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_04 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LA1LD_1LE1RF_1RD0RA_0LE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_0RA1RD_1RE1LF_1LD0LA_0RE0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_05 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LA0LD_1LE0RF_1RF1LC_0RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RA0RD_1RE0LF_1LF1RC_0LG0RF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_06 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE0LE_0LA1LD_1LC1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE0RE_0RA1RD_1RC1LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4194_07 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD1RE_1LB0RA_1RF1RD_1LC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD1LE_1RB0LA_1LF1LD_1RC0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4194_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RA_1RE---_0RC0LF_0LA1LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LA_1LE---_0LC0RF_0RA1RF_1LG0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RF_1LE0LE_1RF1RF_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0LF_1RE0RE_1LF1LF_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_10 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0LD_1RE1LG_1LF1LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD0RD_1LE1RG_1RF1RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_11 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA---_1RE0RF_1RG0RD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA---_1LE0LF_1LG0LD_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_12 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LF_1LA1RF_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RF_1RA1LF_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_13 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0RF_1RE0LA_1LF---_1RB1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0LF_1LE0RA_1RF---_1LB1RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_14 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1LC_1RE1LF_1LC0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1RC_1LE1RF_1RC0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4194_15 : ~halts (TM_from_str "1RB0LB_0RC1RD_1RD---_1LE1RG_1RE1LF_1LG0LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1LD---_1RE1LG_1LE1RF_1RG0RA_0LD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_16 : ~halts (TM_from_str "1RB0LB_0RC1RF_0LD0RA_1LE1LF_0LA1LC_1LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_0RD0LA_1RE1RF_0RA1RC_1RG0LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_17 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0RA_0RE1LF_1RC1RF_0RG1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD0LA_0LE1RF_1LC1LF_0LG1LG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_0LC0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_0RC0RG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_19 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_0RE0LD_0LB---_1RA0RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_0LE0RD_0RB---_1LA0LG_1RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_20 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LG0LD_1RE0LD_1LE0RF_---0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RG0RD_1LE0RD_1RE0LF_---0RB_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_21 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1RD_---0RB_0LG0LF_1LA1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1LD_---0LB_0RG0RF_1RA1RG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_22 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RE1RD_---0LA_1LF1RF_1RG1RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LE1LD_---0RA_1RF1LF_1LG1LC_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4194_23 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LE1RD_1RG1RC_0LF1LB_1RF0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RE1LD_1LG1LC_0RF1RB_1LF0LC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4194_24 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0LC_1RD1LA_0RF---_1LB1RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD0RC_1LD1RA_0LF---_1RB1LG_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
