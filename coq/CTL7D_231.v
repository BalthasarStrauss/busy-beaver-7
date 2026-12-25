(* CTL7D_231.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_00 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LD0LC_0LE1LD_1RE1RF_0RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RD0RC_0RE1RD_1LE1LF_0LA0LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LA0LD_0RE0LF_0RB0RE_0LG1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RA0RD_0LE0RF_0LB0LE_0RG1RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_231_02 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RD0LC_1RE---_1RG0RF_1RA1LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LD0RC_1LE---_1LG0LF_1LA1RA_1RA1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_231_03 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RD0LC_1RE---_1RG0RF_1RA1LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LD0RC_1LE---_1LG0LF_1LA1RE_1RA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RD1LD_0RE0LE_1RA1RF_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LD1RD_0LE0RE_1LA1LF_1LA0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_231_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RB1RC_0RF1RG_1LD0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LE1RA_1LB1LC_0LF1LG_1RD0LC_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_231_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0LB_1RB1RF_1RE0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0RB_1LB1LF_1LE0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_231_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0RE_1RB1RF_1RE0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0LE_1LB1LF_1LE0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_231_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_0RE0RE_1RB1RF_1RE1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_0LE0LE_1LB1LF_1LE1LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_231_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_1LB0RE_1RB1RF_1RE0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_1RB0LE_1LB1LF_1LE0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LE1LA_0RB0RE_0RF0LC_1RG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RE1RA_0LB0LE_0LF0RC_1LG1RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_11 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF0LD_1RA0RB_1RB0LG_1RD0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF0RD_1LA0LB_1LB0RG_1LD0LF_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_12 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RF0LD_0RA0LG_1RC---_0LB1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0LF0RD_0LA0RG_1LC---_0RB1LA_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_13 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB0LG_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB0RG_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_14 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RE0LD_1LB1LG_---0RF_0RG1RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0LE0RD_1RB1RG_---0LF_0LG1LC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RE1LD_0LB1LG_1RA0RC_0RE---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LE1RD_0RB1RG_1LA0LC_0LE---_1LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_16 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0LD_0RE0RB_1RD---_1LA0LC_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RF0RD_0LE0LB_1LD---_1RA0RC_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_17 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_0LE0LD_1LF1LD_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_0RE0RD_1RF1RD_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_18 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_0LE0LD_1LF1LD_0RF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_0RE0RD_1RF1RD_0LF1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_19 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_0LE0LD_1LF1LD_1RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_0RE0RD_1RF1RD_1LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_20 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RA1LD_1RE1LF_---0RC_0LB0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LA1RD_1LE1RF_---0LC_0RB0RB_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_21 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1LE1RA_0LF1RF_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0RE_1RE1LA_0RF1LF_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_22 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RE_1LE0RE_0LF1LF_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LE_1RE0LE_0RF1RF_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_23 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RE_1LE1RA_0LF---_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LE_1RE1LA_0RF---_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_231_24 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_1RE0LA_0LF1RA_0LC1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_1LE0RA_0RF1LA_0RC1RF_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
