(* CTL7D_6848.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6848) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_00 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0LG_1LE1RD_0RG1LF_1LC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA0RG_1RE1LD_0LG1RF_1RC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_01 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LA_1LC0RG_0LF1RE_1RA1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RA_1RC0LG_0RF1LE_1LA1RC_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD1RG_1LE0LE_0RA1LD_0LC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD1LG_1RE0RE_0LA1RD_0RC1LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_03 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LD_0LE0LC_0RF1RG_1RA1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RD_0RE0RC_0LF1LG_1LA1LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_04 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0LA_1RE0LB_0LF---_0LG1RF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0RA_1LE0RB_0RF---_0RG1LF_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---0RD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---0LD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_0LD0RB_0LA1LD_1RF0LD_---0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0RD0LB_0RA1RD_1LF0RD_---0LG_0LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0RB_0RB1RE_1RG0LF_0LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD0LB_0LB1LE_1LG0RF_0RA1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RG_1LA0RB_---0LF_1LC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LG_1RA0LB_---0RF_1RC0RG_1LA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_09 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LC1LD_0RA1RE_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RC1RD_0LA1LE_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_1LC---_1RG0LF_1LF1LB_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA1RD_1RC---_1LG0RF_1RF1RB_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_11 : ~halts (TM_from_str "1RB1LB_0LC1RG_1RF0LD_1RE1LD_0RC1RF_1LF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1LF0RD_1LE1RD_0LC1LF_1RF0LA_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LF_0RE0RF_1LF1RG_1LC0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RF_0LE0LF_1RF1LG_1RC0RA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6848_13 : ~halts (TM_from_str "1RB1LB_0RC1RD_0LD0RE_1LA0RB_1RF1LC_---1RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_0RD0LE_1RA0LB_1LF1RC_---1LG_1RE0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_14 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LD1LC_0RE1RE_1LA0RF_---1RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RD1RC_0LE1LE_1RA0LF_---1LG_1LD1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_15 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_0LA1RC_1LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_0RA1LC_1RE0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_16 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RE0LD_1LC0LA_1LF1RE_---1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0LE0RD_1RC0RA_1RF1LE_---1RD_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6848_17 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_1LA0LD_1RF---_0RG0RC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_1RA0RD_1LF---_0LG0LC_0RA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_18 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LB1RD_1RE1RG_1RA0RF_1LC0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RB1LD_1LE1LG_1LA0LF_1RC0LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_19 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LA0LG_1RE1LA_0RE1RF_0RC---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0RA0RG_1LE1RA_0LE1LF_0LC---_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6848_20 : ~halts (TM_from_str "1RB1LB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_21 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0RC_1RE---_0LF1RA_0LG1LE_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0LC_1LE---_0RF1LA_0RG1RE_1RB0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6848_22 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0RC_1RE---_0LF1RA_0LG1LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0LC_1LE---_0RF1LA_0RG1RE_1RD0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6848_23 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LD_0LB1LE_---1RF_1RG1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1LD0RD_0RB1RE_---1LF_1LG1LC_1RA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6848_24 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD---_1LE0RD_0LF1RD_0RF1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD---_1RE0LD_0RF1LD_0LF1RA_0RE1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
