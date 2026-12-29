(* CTL7D_6479.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6479) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_1LB1LE_0LC1LG_1RC1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_1RB1RE_0RC1RG_1LC1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_---0LE_1LC1LG_1RA0RF_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_---0RE_1RC1RG_1LA0LF_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA0RC_0LE1RC_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA0LC_0RE1LC_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD1LE_1RE0RF_1LE1LA_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1LD1RE_1LE0LF_1RE1RA_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LB0RD_1LA1RC_---1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE1RD_0RB0LD_1RA1LC_---1RG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0RC0LC_1RA---_1RA0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB0RD_0LC0RC_1LA---_1LA0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD0RE_0LE---_1LA0RB_0LF1RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD0LE_0RE---_1RA0LB_0RF1LB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_07 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RF_1LA0RE_1RD0RF_1LB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0RD0LF_1RA0LE_1LD0LF_1RB1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RD_1LE1RG_0RC1LA_1RC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD1LD_1RE1LG_0LC1RA_1LC0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_09 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1LD_0RE0LG_0RC0RF_1RE0LC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0RA1RD_0LE0RG_0LC0LF_1LE0RC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_10 : ~halts (TM_from_str "1RB0LG_0LC1LD_0LA1LA_---0RE_0RC0RF_1RE0LC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_0RA1RA_---0LE_0LC0LF_1LE0RC_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_11 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RC_0RE1LF_1RB1RC_0LF0LA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LC_0LE1RF_1LB1LC_0RF0RA_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_12 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD1LA_1LB1RD_0LF0LB_0LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_0LD1RA_1RB1LD_0RF0RB_0RA---_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6479_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_1LE1LC_1RF0LC_0RB1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_1RE1RC_1LF0RC_0LB1LE_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_14 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_1LE0RB_0LF1LG_1LB1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_1RE0LB_0RF1RG_1RB1RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_15 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LB_1LE0LC_1LA1LG_1LD0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RB_1RE0RC_1RA1RG_1RD0LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_16 : ~halts (TM_from_str "1RB0RB_0LC0LD_---1LA_1RF1LE_0RB0LB_1RG1RD_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RD_---1RA_1LF1RE_0LB0RB_1LG1LD_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_17 : ~halts (TM_from_str "1RB0RB_0LC1RA_1RE1LD_0RA0LE_1RF0LE_1LC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_1LE1RD_0LA0RE_1LF0RE_1RC1LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_18 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD0RA_1LE0LA_1LF0LG_1LD---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD0LA_1RE0RA_1RF0RG_1RD---_0RA1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_19 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD0RA_1LD0LE_1RB---_1LF0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RF_0LD0LA_1RD0RE_1LB---_1RF0RG_0RA1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6479_20 : ~halts (TM_from_str "1RB0RB_0RC1LF_0RD1LG_1LE1RF_0LE1RF_1RC---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0LD1RG_1RE1LF_0RE1LF_1LC---_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6479_21 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RE0LD_0LC1LF_0RA1LA_0LG---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LE0RD_0RC1RF_0LA1RA_0RG---_0RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LB_1LE0RA_0LF1LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RB_1RE0LA_0RF1RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_23 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LC1RB_0RE---_0RF0RE_0RB0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RC1LB_0LE---_0LF0LE_0LB0RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6479_24 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LF0LD_1LA1LG_1RF---_0RB1RG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_1RF0RD_1RA1RG_1LF---_0LB1LG_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
