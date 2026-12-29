(* CTL7D_6723.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6723) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_00 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_0RE0RA_1LA---_0LG1LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_0LE0LA_1RA---_0RG1RF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0RA_0RF---_0LG1LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LC_1LE0LA_0LF---_0RG1RF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_02 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD1LE_0RG0RC_1LF1LF_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_1RD1RE_0LG0LC_1RF1RF_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6723_03 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RE_0RE0LF_1LA0RF_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LE_0LE0RF_1RA0LF_1LG0RA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_04 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD1LE_1LA1RB_1LF0RE_0LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD1RE_1RA1LB_1RF0LE_0RC0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_05 : ~halts (TM_from_str "1RB0LC_0LA1LE_0RD1LE_1LA0RF_---0LF_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_0LD1RE_1RA0LF_---0RF_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_06 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_1LE0RC_0LC0LG_1RD0LF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RF0LD_1RE0LC_0RC0RG_1LD0RF_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_07 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LE0RD_1LB0RC_1RD0LF_0LG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1RE0LD_1RB0LC_1LD0RF_0RG0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6723_08 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RA1LD_1RE0LF_0LA1RA_---1LG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1LA1RD_1LE0RF_0RA1LA_---1RG_1RE0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6723_10 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LD1LB_1RD0RE_0RA0LA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RD1RB_1LD0LE_0LA0RA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_11 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LD1RC_1RF0LE_0LD0LC_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1RD1LC_1LF0RE_0RD0RC_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_12 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF0LE_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF0RE_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_13 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF1LC_---1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF1RC_---1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_14 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF1LC_0LE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF1RC_0RE1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_15 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF1LC_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF1RC_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_16 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE1LG_0RF1LC_---1RA_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE1RG_0LF1RC_---1LA_1LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_17 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA0LF_1LC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA0RF_1RC1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_18 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA1LF_0RD0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA1RF_0LD0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_19 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RF_1LE0LG_1RA1LC_1RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LF_1RE0RG_1LA1RC_1LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_20 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RF_1LE0LG_1RB1LC_1RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LF_1RE0RG_1LB1RC_1LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_21 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD1LC_1RE1LA_1LA0RF_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD1RC_1LE1RA_1RA0LF_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_22 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_1RG0RF_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_1LG0LF_1LA0RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6723_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_1RG1LB_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_1LG1RB_1LA0RF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6723_24 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LA_0LE1RB_0LA0RF_1RB---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0RA_0RE1LB_0RA0LF_1LB---_1RE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
