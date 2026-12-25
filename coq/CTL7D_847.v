(* CTL7D_847.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 847) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_847_00 : ~halts (TM_from_str "1RB0LF_0LC1RA_---1LD_1LE0LG_0RA1LB_1LG0RA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_---1RD_1RE0RG_0LA1RB_1RG0LA_0RE1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_01 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1LG_1RF1RF_1LD0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1RG_1LF1LF_1RD0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_02 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE1LF_1RF1RF_1LC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_1LE1RF_1LF1LF_1RC0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_1LE0RD_1RE0LG_0LA1RF_0RC1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1RE0LD_1LE0RG_0RA1LF_0LC1RB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_847_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LE0RE_0LA1RF_0LG0RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_1RE0LE_0RA1LF_0RG0LF_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RG_1LE1LD_0RA0RD_0LE0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LG_1RE1RD_0LA0LD_0RE0RD_0LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_06 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RA1LB_---1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LA1RB_---1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_07 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---0RG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---0LG_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_08 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_0RA0LA_0LG0LE_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_0LA0RA_0RG0RE_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_09 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA0RC_---1RE_1RC0LA_1LB1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RA0LC_---1LE_1LC0RA_1RB1RG_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_10 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RD_1LE1RA_1LA0LC_0LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LD_1RE1LA_1RA0RC_0RG0RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_847_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RF_1RE1LA_1LD1RG_0LD1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LF_1LE1RA_1RD1LG_0RD1RD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_0RD1RD_1RE0RG_0LA0RA_1LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_0LD1LD_1LE0LG_0RA0LA_1RA1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_13 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RA_1RD1LE_1LA1LC_0RG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LA_1LD1RE_1RA1RC_0LG0RE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LC1LD_0LE---_1LF1LD_1LA0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RC1RD_0RE---_1RF1RD_1RA0RB_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_15 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD0LA_1LE1RG_1RA0RB_---1LB_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1LD0RA_1RE1LG_1LA0LB_---1RB_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_16 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1LE1LD_1LG1RA_0LA1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1RE1RD_1RG1LA_0RA1RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD0RG_1LE---_0LA1LA_1LD1LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD0LG_1RE---_0RA1RA_1RD1RF_0LE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_18 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LD_1RB1RG_1LA0LC_1RD0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RD_1LB1LG_1RA0RC_1LD0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_847_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_1LE0LB_0RA0LD_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LG_1RE0RB_0LA0RD_1RA1RB_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_20 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LC1LD_0RE0LG_1RG1RB_---1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RC1RD_0LE0RG_1LG1LB_---1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_21 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0LC_1LE0RF_1LC0LE_1LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0RC_1RE0LF_1RC0RE_1RC1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_22 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LD1RD_0RB1LE_0RF0LC_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RD1LD_0LB1RE_0LF0RC_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_23 : ~halts (TM_from_str "1RB0LF_1LC---_1RF0LD_1LE1LC_0RD1LE_1RA1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LF0RD_1RE1RC_0LD1RE_1LA1LG_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_847_24 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RF0LD_1RE0LA_0RC0RG_1LA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LF0RD_1LE0RA_0LC0LG_1RA0LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
