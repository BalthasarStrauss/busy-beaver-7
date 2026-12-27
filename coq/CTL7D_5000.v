(* CTL7D_5000.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5000) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5000_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD0LB_1RE1LC_1RA1RC_1RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD0RB_1LE1RC_1LA1LC_1LE1LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA0LD_0LE0RG_0RB0LC_0RE1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LA0RD_0RE0LG_0LB0RC_0LE1LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5000_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RA1LD_1RB1LG_0RC0LF_1LE1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LA1RD_1LB1RG_0LC0RF_1RE1RB_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE0LB_0RA1RG_1LG---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RC_1LE0RB_0LA1LG_1RG---_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5000_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RF1LD_1LE0LB_1LA0RD_0LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LF1RD_1RE0RB_1RA0LD_0RG1LA_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_07 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1LE_1RG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1RE_1LG0RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_08 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LE---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RE---_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA0RD_1LB1RD_1LB0LB_0RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA0LD_1RB1LD_1RB0RB_0LG0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1RE1LA_0RF0LE_1RG1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1LE1RA_0LF0RE_1LG1RB_0LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0LD_0RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0RD_0LG0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_1LB0LC_0RF---_1LG0RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_1RB0RC_0LF---_1RG0LF_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_1LB0LC_0RA---_1RA0RG_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_1RB0RC_0LA---_1LA0LG_1LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LG0LD_1LE0RB_1RA---_1LD1RB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RG0RD_1RE0LB_1LA---_1RD1LB_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_1LE0LC_1RA---_1LG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_1RE0RC_1LA---_1RG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_16 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD1LD_1LA1LE_---0LC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LD1RD_1RA1RE_---0RC_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5000_17 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LG0RB_1LE1RB_1LF0LE_1RA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RG0LB_1RE1LB_1RF0RE_1LA1RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LD_1LA1LF_0RA0RD_1LG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RD_1RA1RF_0LA0LD_1RG0RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5000_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_1LB---_1LG1LF_0RA0RC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE0RD_1RB---_1RG1RF_0LA0LC_0RB1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5000_20 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_1LA0RB_1RG0RA_0LF0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RB_1RA0LB_1LG0LA_0RF0LB_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_21 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LD_1RA0LC_0RB0LB_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RD_1LA0RC_0LB0RB_1LG0LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5000_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE0LD_0LC1LC_1RA0LC_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RE0RD_0RC1RC_1LA0RC_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5000_23 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0LC_1RE1LG_1LA---_0RB0RE_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0RC_1LE1RG_1RA---_0LB0LE_0LG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5000_24 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LC_1LE0LA_0RB---_0LG1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RC_1RE0RA_0LB---_0RG1LG_1LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
