(* CTL7D_4931.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4931) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4931_00 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LG0RD_1RE---_1LA0LA_0RC1RB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_0RG0LD_1LE---_1RA0RA_0LC1LB_0RG0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_0LE0LA_1RF1RG_1RB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_0RE0RA_1LF1LG_1LB0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_1RG0LD_---1LG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_1LG0RD_---1RG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_03 : ~halts (TM_from_str "1RB1LE_0LC1LB_---1LD_1LE0LD_1RF1RE_1RB0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RB_---1RD_1RE0RD_1LF1LE_1LB0LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_0LD1LC_1RE0RA_1RF---_1LG1RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0RD1RC_1LE0LA_1LF---_1RG1LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LE1LA_0RB0RG_---1LF_1LA0LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_1RE1RA_0LB0LG_---1RF_1RA0RF_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE0LB_0LA1LF_0LD0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RE0RB_0RA1RF_0RD0RF_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_07 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_1LA---_1LF0LA_0LG1LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_1RA---_1RF0RA_0RG1RF_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_08 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0LE_1LE0LF_1RB0LD_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0RE_1RE0RF_1LB0RD_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_09 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0LG_1LA0LF_1RF0LA_1LC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0RG_1RA0RF_1LF0RA_1RC0LE_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4931_10 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LE_1LA0RF_1LC0LD_1RB1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RE_1RA0LF_1RC0RD_1LB1LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4931_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_0RD---_1LE1RB_1LF0LG_1LA1RE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_0LD---_1RE1LB_1RF0RG_1RA1LE_0RE0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4931_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_0RD0LB_1LE1RB_1LF0LG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_0LD0RB_1RE1LB_1RF0RG_1RA0RA_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_13 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1RC_1RB1LG_0LF0LD_1LC---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1LC_1LB1RG_0RF0RD_1RC---_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LE0LF_0LA0LB_0RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RE0RF_0RA0RB_0LG0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_15 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RB_0LF0LA_1LB---_1LA1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LB_0RF0RA_1RB---_1RA1RG_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_16 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LF_0LC1LG_1RD0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RF_0RC1RG_1LD0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RA_1LE1LD_1RA1LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LA_1RE1RD_1LA1RF_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_18 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_0LE---_0LG1LF_0LD1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_0RE---_0RG1RF_0RD1RA_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_19 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RG_1LA0LF_---1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LC_1RC0LG_1RA0RF_---1RG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4931_20 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RD0LB_---1RE_1RA1RD_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LD0RB_---1LE_1LA1LD_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_21 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LB_1RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RB_1LA0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LG_1LA1LB_1RA1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RG_1RA1RB_1LA1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0RG_1LA1LB_1RA1RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0LG_1RA1RB_1LA1LB_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4931_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LG0LD_0LE0LC_1LA1LB_1RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RG0RD_0RE0RC_1RA1RB_1LA1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
