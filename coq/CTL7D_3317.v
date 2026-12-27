(* CTL7D_3317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3317_00 : ~halts (TM_from_str "1RB0RG_0RC1LD_1RD1RF_1LE0LD_1LB1LA_---1RD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1LD1LF_1RE0RD_1RB1RA_---1LD_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD---_1LE1RD_1RA1LF_0LD0LE_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD---_1RE1LD_1LA1RF_0RD0RE_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3317_02 : ~halts (TM_from_str "1RB0RG_1LC---_0RF0LD_1LE0LA_1RF0RA_0RG1RC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LF0RD_1RE0RA_1LF0LA_0LG1LC_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_03 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1RC_1RE0RD_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1LC_1LE0LD_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3317_04 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD1LC_0RE1LB_0RB1RF_---1RA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RD1RC_0LE1RB_0LB1LF_---1LA_1LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_05 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LF1RD_0RC0LE_---1RC_0LA1LA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1RF1LD_0LC0RE_---1LC_0RA1RA_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_1LE1LA_1LF0LA_1RG---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_1RE1RA_1RF0RA_1LG---_0RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA1LD_1LE---_1LF1LB_1LC0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA1RD_1RE---_1RF1RB_1RC0RE_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE1LD_1RE0RF_1RA1RB_0LC0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LE1RD_1LE0LF_1LA1LB_0RC0RF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_1RE1LD_0RF1RA_1LF0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---0RD_1LE1RD_0LF1LA_1RF0RD_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE1LF_0RC1RF_0LC1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA0RD_0RE1RF_0LC1LF_0RC1RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_0LE0RE_1LA1LD_1RA1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_0RE0LE_1RA1RD_1LA1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0LE0LB_0RA0RG_---0RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0RE0RB_0LA0LG_---0LA_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LF1LD_1LE0RA_1LC0RD_1RE1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RF1RD_1RE0LA_1RC0LD_1LE1RC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_0LC1LF_0RC1LB_1LD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_0RC1RF_0LC1RB_1RD1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_16 : ~halts (TM_from_str "1RB0RG_1LC1LB_---1LD_1LE0LD_1LF0LA_1RG1LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_---1RD_1RE0RD_1RF0RA_1LG1RA_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_17 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_1LC0LF_1RA0RC_1LD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_1RC0RF_1LA0LC_1RD0LA_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_18 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RA1RD_0RF1LE_0LF0LE_1RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LA1LD_0LF1RE_0RF0RE_1LC0RB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_19 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RG0LD_1RE0LE_0RB1LA_0RA---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LG0RD_1LE0RE_0LB1RA_0LA---_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_20 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LB_---1RE_1RF0LA_0RC1RA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LD0RB_---1LE_1LF0RA_0LC1LA_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE0LD_0RF1RA_1RF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE0RD_0LF1LA_1LF1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_22 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RE0LD_1LB1LD_0LD1RF_---0RA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LE0RD_1RB1RD_0RD1LF_---0LA_0LE1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3317_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RE1LD_0LC1LF_1RF---_1LB0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LE1RD_0RC1RF_1LF---_1RB0LA_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3317_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA0LC_0RF0LF_1RD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RD_1LA0RC_0LF0RF_1LD1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
