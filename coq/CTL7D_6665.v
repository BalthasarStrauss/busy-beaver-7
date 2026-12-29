(* CTL7D_6665.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6665) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_00 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RB_1LF1LA_0RF1LD_1LB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LB_1RF1RA_0LF1RD_1RB1RG_---1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_01 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD0LF_1RE1RB_1RF1RG_1LA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0LD0RF_1LE1LB_1LF1LG_1RA1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6665_02 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RE_1LA1RD_0RF0RA_---0RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LE_1RA1LD_0LF0LA_---0LG_1LD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_03 : ~halts (TM_from_str "1RB0LC_1LA1RA_1LD0RF_1LE---_1LB1LG_0RG0RA_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1RD0LF_1RE---_1RB1RG_0LG0LA_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LG_1RE---_0RF1RC_0LA1LA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RG_1LE---_0LF1LC_0RA1RA_1RF0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_05 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RF0LD_1RE0LD_0LE1LA_1LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LF0RD_1LE0RD_0RE1RA_1RG0LB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_07 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_08 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_09 : ~halts (TM_from_str "1RB0LC_1RC0RD_0RD0LB_1LE1RF_1LA---_1RG0RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0LD0RB_1RE1LF_1RA---_1LG0LC_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_1RA1LE_0RG1LC_0RB1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1LF_1LA1RE_0LG1RC_0LB1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_11 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_1LE0RG_0RB0LA_1RD0RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_---1RD_1RE0LG_0LB0RA_1LD0LA_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD---_0LE1RF_0RA1LD_1RG0RE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD---_0RE1LF_0LA1RD_1LG0LE_1LC1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_13 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LF0LD_1LE0LD_1RF0LG_1LA0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RF0RD_1RE0RD_1LF0RG_1RA0LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_15 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LF0RD_0LB0RE_1LD0RG_0RB0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RF0LD_0RB0LE_1RD0LG_0LB0LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6665_16 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LE_1RA0LE_1LB1LA_0RD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RE_1LA0RE_1RB1RA_0LD0LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6665_17 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6665_18 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LG0RD_1LA1LA_0LF0RB_---1LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RG0LD_1RA1RA_0RF0LB_---1RG_1LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6665_19 : ~halts (TM_from_str "1RB0LE_1RC0LC_0LD0RG_1RA1LD_---0LF_0RA1RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_0RD0LG_1LA1RD_---0RF_0LA1LB_1LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_20 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RB_1LA0RA_0LD0LF_1LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LB_1RA0LA_0RD0RF_1RG0RC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_1LE1RE_0LA0RD_1RB---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_1RE1LE_0RA0LD_1LB---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1LF1RE_0LB0RD_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LG_1RF1LE_0RB0LD_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_23 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RA_1LE1RE_0LA0RF_0LC---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LA_1RE1LE_0RA0LF_0RC---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6665_24 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LF_1LE0RG_1LF1RF_0LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RF_1RE0LG_1RF1LF_0RA0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
