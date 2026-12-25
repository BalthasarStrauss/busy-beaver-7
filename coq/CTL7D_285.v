(* CTL7D_285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_285_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE1LD_0LB1LG_0RB0RA_1LD1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LE1RD_0RB1RG_0LB0LA_1RD1LE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LE1RD_0RF0RC_0LA0RE_1LE0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RE1LD_0LF0LC_0RA0LE_1RE0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LD0LB_1RE0LG_0RA0RF_---1LA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RD0RB_1LE0RG_0LA0LF_---1RA_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_---0RA_1RE1LB_1LF0RG_0RG0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_---0LA_1LE1RB_1RF0LG_0LG0RF_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_04 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LD0LC_1RE0RA_1RF---_0RG0RC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_0RD0RC_1LE0LA_1LF---_0LG0LC_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_285_05 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LE0LD_1RA1LB_0RF1RG_---1RE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1RE0RD_1LA1RB_0LF1LG_---1LE_1RC1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_06 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RF0LD_1LA0RG_0LB1LE_---1RG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0LF0RD_1RA0LG_0RB1RE_---1LG_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_07 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RD0LD_0LE0RF_0LB0RG_1RC---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1LD0RD_0RE0LF_0RB0LG_1LC---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_08 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LD0LC_1RE0LB_1RF1LF_0RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_0RD0RC_1LE0RB_1LF1RF_0LA0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_09 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RE1LD_0LB1LA_1RF1RE_1LD0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_0LE1RD_0RB1RA_1LF1LE_1RD0LC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_285_10 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RE0RA_1RC---_1LF1RD_0RD0LB_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_1LE0LA_1LC---_1RF1LD_0LD0RB_1LG0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_11 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LD0LC_1LE1LA_1RF1LE_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_1RD0RC_1RE1RA_1LF1RE_1LG0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_---0RA_1LE0RF_0LF1LE_1RG0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_---0LA_1RE0LF_0RF1RE_1LG0RG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1LD_1LB1LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1RD_1RB1RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_14 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF1LA_1RA0LE_1RC0LA_0RB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_0LF1RA_1LA0RE_1LC0RA_0LB1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_15 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RD1LC_0RF0LE_0LB1LA_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1LD1RC_0LF0RE_0RB1RA_1LA0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_16 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RB0RC_1LE0RF_0LF0LE_1LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_0LB0LC_1RE0LF_0RF0RE_1RG1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_17 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0LC_1LE0LG_0RC1RF_1RC1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA0RC_1RE0RG_0LC1LF_1LC1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_18 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA1LD_1LC0RE_0LC1RF_0RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA1RD_1RC0LE_0RC1LF_0LG0LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_19 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LE1LA_0RF0RC_0LA1LA_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RE1RA_0LF0LC_0RA1RA_0LG0LC_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_285_20 : ~halts (TM_from_str "1RB0LD_1LC1RE_---1LD_0LE0LA_1RA0RF_1RG1RE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_---1RD_0RE0RA_1LA0LF_1LG1LE_1RE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_21 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA0LD_1LA0LF_1RF1RG_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RA0RD_1RA0RF_1LF1LG_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_22 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0LF0LC_1RF---_1RG0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RA1LC_0RF0RC_1LF---_1LG0LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_23 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0RA_1LA1LC_1RC1RF_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0LA_1RA1RC_1LC1LF_0LG---_0RE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_285_24 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD0RA_1LA1LF_1RC1RA_---0LG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LD0LA_1RA1RF_1LC1LA_---0RG_0RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
