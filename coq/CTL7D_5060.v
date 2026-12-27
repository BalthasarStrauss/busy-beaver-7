(* CTL7D_5060.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5060) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5060_00 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RE0LD_1LB0RE_1RF---_1RG1RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LE0RD_1RB0LE_1LF---_1LG1LE_1RA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LA1RD_1LE---_1LG1RF_0RC1RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RA1LD_1RE---_1RG1LF_0LC1LE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LD1LB_1LA1LC_1RA1RF_0RA---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RD1RB_1RA1RC_1LA1LF_0LA---_1LC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_0RA1LC_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_0LA1RC_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_04 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_0RF0LE_---1RF_1LA1RD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_0LF0RE_---1LF_1RA1LD_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_05 : ~halts (TM_from_str "1RB0LG_0LC1RC_0LE1LD_1LC1RF_1RF---_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0RE1RD_1RC1LF_1LF---_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_06 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RD1LC_1RA1LE_---0LF_1RD0LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_1LD1RC_1LA1RE_---0RF_1LD0RD_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD1RA_0LE0RB_1LA---_1LD1LB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD1LA_0RE0LB_1RA---_1RD1RB_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_08 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LC_1LE0LC_1LF---_0RA1RD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RC_1RE0RC_1RF---_0LA1LD_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0LF_1LE1LD_0RA0LF_1RB1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0RF_1RE1RD_0LA0RF_1LB1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_10 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LD0RF_1LE1LC_1LA1LD_1RA1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_0RD0LF_1RE1RC_1RA1RD_1LA1LC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5060_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0LC_0RE---_1RF1RB_1LB0LA_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD0RC_0LE---_1LF1LB_1RB0RA_0RB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_12 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RF_0LE0LF_0RE0LF_1LA1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LF_0RE0RF_0LE0RF_1RA1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_13 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1LC_1LE0RF_1LA0LD_0RC1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1RC_1RE0LF_1RA0RD_0LC1LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_14 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1RD_0RB1LE_1LD1LD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1LD_0LB1RE_1RD1RD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_15 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD---_1RE0LD_1LG1RF_0RE0RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD---_1LE0RD_1RG1LF_0LE0LA_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5060_16 : ~halts (TM_from_str "1RB0LG_1LC0LA_0RD0LB_1RE1RD_0RF0RC_1LB---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_0LD0RB_1LE1LD_0LF0LC_1RB---_1LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_17 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0LD_1LE0RG_0RF0LB_0LC1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---0RD_1RE0LG_0LF0RB_0RC1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5060_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_19 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE1RD_0LD1RE_1LF0RC_---0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE1LD_0RD1LE_1RF0LC_---0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_20 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE---_1LF0RG_1LA0LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE---_1RF0LG_1RA0RF_0RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1RA0RG_0LF0RC_1RB1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB0RD_1LA0LG_0RF0LC_1LB1RA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_22 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RE1LD_1LA0RE_---1RF_1LC1RC_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_1LE1RD_1RA0LE_---1LF_1RC1LC_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_23 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0LC_1RE0RA_1LB0RC_---0LB_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1LD0RC_1LE0LA_1RB0LC_---0RB_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5060_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF1LD_1RE0LC_1RG1RB_0RD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF1RD_1LE0RC_1LG1LB_0LD1LA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
