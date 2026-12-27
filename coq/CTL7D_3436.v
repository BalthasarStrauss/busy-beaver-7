(* CTL7D_3436.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3436) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3436_00 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD0LD_1LA1LD_0RC1RF_---0RE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD0RD_1RA1RD_0LC1LF_---0LE_1LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_01 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RE0RD_1LA1LA_1LF0RG_1LD---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0LE0LD_1RA1RA_1RF0LG_1RD---_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_02 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RD1LA_0RE1LA_0LF0RA_0RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LD1RA_0LE1RA_0RF0LA_0LG---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD1LC_0LE0RB_1RF1RA_0RD---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD1RC_0RE0LB_1LF1LA_0LD---_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LE0RD_1RC1LF_---1RD_0RE1LA_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RE0LD_1LC1RF_---1LD_0LE1RA_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_0RE1LA_1LF0LB_1LC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_0LE1RA_1RF0RB_1RC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_06 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LC0RD_0RB1LE_0LF1LE_1RD0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RC0LD_0LB1RE_0RF1RE_1LD0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LC1RD_0LE0LD_1RF0RA_1RE---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RC1LD_0RE0RD_1LF0LA_1LE---_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LG_1RE0RD_1LC1RF_1RD---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RG_1LE0LD_1RC1LF_1LD---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3436_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LB1LD_1RE0LE_1RD1RF_1LG0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_1RB1RD_1LE0RE_1LD1LF_1RG0LB_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3436_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LD0RA_0RD1LE_1RF1LB_1LA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_1RD0LA_0LD1RE_1LF1RB_1RA1LC_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1RF1LA_0LA1LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1LF1RA_0RA1RB_0LD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_12 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0RB_1LE0LF_1LF0LC_0LA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0LB_1RE0RF_1RF0RC_0RA1LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_13 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LD_0RE0RC_1LF1RA_0LA---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD0RD_0LE0LC_1RF1LA_0RA---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_14 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1LC_0RE0LD_0LA1RF_1RF0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD1RC_0LE0RD_0RA1LF_1LF0LG_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_15 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_16 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LE0RD_0RB1LB_1RA0LA_---0RE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RE0LD_0LB1RB_1LA0RA_---0LE_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA0RC_1LE1RF_0LF---_0RA0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA0LC_1RE1LF_0RF---_0LA0RG_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_18 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE1LA_0LE1RC_1RF0RD_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE1RA_0RE1LC_1LF0LD_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0RD_1LF1LA_0RD1LE_1LG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0LD_1RF1RA_0LD1RE_1RG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_20 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1RD_1LA1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1LD_1RA1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0RC1LD_1LA---_0RB1LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0LC1RD_1RA---_0LB1RA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_22 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE0LD_0RB0LC_1LF0LF_1RA---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LE0RD_0LB0RC_1RF0RF_1LA---_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_23 : ~halts (TM_from_str "1RB0LG_1LC1LB_1LD1LA_1LE---_0RF1RE_0LB1RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1RD1RA_1RE---_0LF1LE_0RB1LE_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3436_24 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0RE0RF_---1RA_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0LE0LF_---1LA_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
