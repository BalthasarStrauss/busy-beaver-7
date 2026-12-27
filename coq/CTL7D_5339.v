(* CTL7D_5339.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5339) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD0RA_0RE1RG_1LA0RA_1LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD0LA_0LE1LG_1RA0LA_1RA1RC_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_01 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RD0RB_0LE0LA_1LA0LB_0LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LD0LB_0RE0RA_1RA0RB_0RG1LF_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5339_02 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0RD_1LA0RF_1LA0RG_0LA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1LE0LD_1RA0LF_1RA0LG_0RA1RF_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LC1LA_0RB1RE_1RA1RB_1LG1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RC1RA_0LB1LE_1LA1LB_1RG1RB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE0RD_0LB1RC_1LA0LF_1LB---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RE0LD_0RB1LC_1RA0RF_1RB---_0LD1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1RB_0LE1RE_1RF0RE_1RC0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RG1LB_0RE1LE_1LF0LE_1LC0RB_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_06 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RE_1LB1LD_1RA1RF_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LE_1RB1RD_1LA1LF_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LE0LC_1RF0LD_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RE0RC_1LF0RD_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_08 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RG_1LE0LE_0LA1RA_---0LD_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LG_1RE0RE_0RA1LA_---0RD_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_09 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD---_0RF0LE_0LA0LD_1RA1RD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD---_0LF0RE_0RA0RD_1LA1LD_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_10 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1LA_0LD0RE_1LB0RC_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1RA_0RD0LE_1RB0LC_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RA_1RE0LB_1LF---_0LG1LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LA_1LE0RB_1RF---_0RG1RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_12 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LF1RD_1LE---_1RA0LB_1RE1LD_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RF1LD_1RE---_1LA0RB_1LE1RD_0LE0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_13 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LF1RD_1LE---_1RA0LB_1RE1LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RF1LD_1RE---_1LA0RB_1LE1RD_0LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_14 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RD1LB_0RE0RF_1RF1RE_0RA1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LD1RB_0LE0LF_1LF1LE_0LA1LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_15 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF1LA_1LE0RC_1LB0LB_1RA0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF1RA_1RE0LC_1RB0RB_1LA0LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_16 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RF1LA_1LE0RC_1RB0LB_1RE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LF1RA_1RE0LC_1LB0RB_1LE0LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_17 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1LC_0RC1LA_---1RF_1RA1RB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1RC_0LC1RA_---1LF_1LA1LB_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0RD_0LB1RC_1LA1RF_0RD1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0LD_0RB1LC_1RA1LF_0LD1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5339_19 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LF1RD_0RB1LE_0RC0LC_1LA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RF1LD_0LB1RE_0LC0RC_1RA0RA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_20 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LA1LD_1LA1RE_0RB0RF_1LB1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RA1RD_1RA1LE_0LB0LF_1RB1LB_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5339_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LE0RB_0RC0LE_1LF1RA_1LA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RE0LB_0LC0RE_1RF1LA_1RA0RC_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_22 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LF1LA_1RB1RE_1LD0RB_---1LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RF1RA_1LB1LE_1RD0LB_---1RG_0RE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_23 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA1LD_0LB1LD_0LC0RF_0RE1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA1RD_0RB1RD_0RC0LF_0LE1LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5339_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RB1LD_1LE---_0RF0LB_0RA1LG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LB1RD_1RE---_0LF0RB_0LA1RG_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
