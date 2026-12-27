(* CTL7D_3608.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3608) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_00 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1LD_0LE---_1LF0RC_1LA0RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1RD_0RE---_1RF0LC_1RA0LA_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3608_01 : ~halts (TM_from_str "1RB0LA_0LC1RE_1RE1LD_1LE0RA_0RF1LG_---1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LE_1LE1RD_1RE0LA_0LF1RG_---1LG_1RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_02 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA1RF_1RF1LE_0RG1LD_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RA1LF_1LF1RE_0LG1RD_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3608_03 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD0RF_1LE0LA_---1LA_0LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD0LF_1RE0RA_---1RA_0RC1LG_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_04 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RC_1LE0RA_1LB1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LC_1RE0LA_1RB1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_05 : ~halts (TM_from_str "1RB0LA_0RC1LF_0RD0LA_1LE1RC_1LF---_1LG1LB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_0LD0RA_1RE1LC_1RF---_1RG1RB_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3608_06 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0LA_0RE1RF_0LF0RB_1LC0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0RA_0LE1LF_0RF0LB_1RC0LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_07 : ~halts (TM_from_str "1RB0LA_0RC1RE_1RD0LG_1LB---_1RF0RF_1LA0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_1LD0RG_1RB---_1LF0LF_1RA0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LC1LD_0RA0LE_1RF1LE_0RD0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1RC1RD_0LA0RE_1LF1RE_0LD0RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_09 : ~halts (TM_from_str "1RB0LA_1LC---_0RD1RC_1RE1LD_1LF1RA_1LG1LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LD1LC_1LE1RD_1RF1LA_1RG1RF_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_10 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE0LD_1LE1LC_0RF1RA_1RA1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RE0RD_1RE1RC_0LF1LA_1LA1LE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_11 : ~halts (TM_from_str "1RB0LA_1RC0RF_1RD---_0RE1LD_1LE1LA_1LD1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1LD---_0LE1RD_1RE1RA_1RD1LG_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_12 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RE_1LE1RF_0LE1LA_0RF0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LE_1RE1LF_0RE1RA_0LF0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_13 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1LE0LD_1RF0LE_1RF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1RE0RD_1LF0RE_1LF0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_14 : ~halts (TM_from_str "1RB0LB_0LC0RA_---1LD_1RE1LG_1RF0LF_1RA1RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_---1RD_1LE1RG_1LF0RF_1LA1LE_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1LD_1LE0RB_1LF0RF_1RD0LG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1RD_1RE0LB_1RF0LF_1LD0RG_1RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_16 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LE1LD_1LB0LF_1RF1LB_0RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RE1RD_1RB0RF_1LF1RB_0LA---_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_17 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_1RG0RF_0RC1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_1LG0LF_0LC1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_18 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LA_1RE1LG_1LF0RB_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD0RA_1LE1RG_1RF0LB_0RA1RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_19 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RF_0LE0RG_0LA1LE_0RD---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD1LF_0RE0LG_0RA1RE_0LD---_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_20 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE1RB_0LF0LF_1RC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE1LB_0RF0RF_1LC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_21 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0RF_1LE0LC_1LA0RD_1LC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0LF_1RE0RC_1RA0LD_1RC1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3608_22 : ~halts (TM_from_str "1RB0LB_0RC1RD_0LD0RF_1LE0RE_1RA0LE_1LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_0RD0LF_1RE0LE_1LA0RE_1RG0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3608_23 : ~halts (TM_from_str "1RB0LB_0RC1RE_0LD0RG_0RE---_1LF1RB_0LA0LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_0RD0LG_0LE---_1RF1LB_0RA0RF_1LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3608_24 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0RA_1LE1LC_0LA1LF_1LD---_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_0RD0LA_1RE1RC_0RA1RF_1RD---_0LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
