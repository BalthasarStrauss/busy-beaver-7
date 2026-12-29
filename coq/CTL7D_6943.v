(* CTL7D_6943.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6943) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_00 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_0RE1RF_1LB0LC_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_0LE1LF_1RB0RC_0LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_01 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0LD_0RE---_1LA0LG_1LF0RB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RE0RD_0LE---_1RA0RG_1RF0LB_1LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6943_02 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0LG_1LG0LE_1RF---_0RF1RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB0RG_1RG0RE_1LF---_0LF1LC_0RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6943_03 : ~halts (TM_from_str "1RB0LB_0LC0RC_1RE1LD_0LE1RG_0RF1RA_1RD---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_1LE1RD_0RE1LG_0LF1LA_1LD---_1RG0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE1LD_0LE0LF_1RA0RC_0LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE1RD_0RE0RF_1LA0LC_0RA1RG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1RE0RB_1LF---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1LG_1LE0LB_1RF---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_06 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0RG_1LD1LE_0LF1RC_---1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0LG_1RD1RE_0RF1LC_---1RB_0RA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LB1LF_0LA1LA_0RF1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RB1RF_0RA1RA_0LF1LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_08 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RG_1RE0LA_0RA1RF_1LB1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD1LG_1LE0RA_0LA1LF_1RB1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RE_0RE---_1LF0RF_1RE1LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1LE_0LE---_1RF0LF_1LE1RG_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_10 : ~halts (TM_from_str "1RB0LC_0LA1LB_0RD0LE_1RE1RD_1LA1RF_1LC0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_0LD0RE_1LE1LD_1RA1LF_1RC0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LD1LC_1RE1LG_1RA1LB_---1RD_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1RD1RC_1LE1RG_1LA1RB_---1LD_0RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6943_12 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1LB_1RE1RB_0RF0LA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_0RD1RB_1LE1LB_0LF0RA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_13 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF0LE_1LC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF0RE_1RC1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_14 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA0LF_1LC1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA0RF_1RC1RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_15 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LG_0LE0LE_1LA0LF_0RD1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0RG_0RE0RE_1RA0RF_0LD1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_16 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0LG_0LE0LF_1LA0LF_0RD1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_1RD0RG_0RE0RF_1RA0RF_0LD1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6943_17 : ~halts (TM_from_str "1RB0LC_0RC1RD_0RD0LG_1LE0RE_1LF0RD_1LA1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0LD0RG_1RE0LE_1RF0LD_1RA1RC_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1LF_0RG1RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1RF_0LG1LB_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_19 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0LD_1RE1LA_0RE0RF_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0RD_1LE1RA_0LE0LF_1LG---_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_20 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LA1RD_1LB1LA_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RF_1RA1LD_1RB1RA_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_21 : ~halts (TM_from_str "1RB0LD_0RC0RF_0RD0LC_1LE0RB_0LF0RB_1RG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_0LD0RC_1RE0LB_0RF0LB_1LG0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1LD_1LE1RB_1LA1RF_---1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA1RD_1RE1LB_1RA1LF_---1LG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6943_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE---_0RB0LG_1RC1RD_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RB_1RE---_0LB0RG_1LC1LD_0RF1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6943_24 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RD1LB_0RF0LE_1RC0LC_1RA0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1LD1RB_0LF0RE_1LC0RC_1LA0LA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
