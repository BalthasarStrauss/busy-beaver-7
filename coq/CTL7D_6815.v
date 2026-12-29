(* CTL7D_6815.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6815) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_1RF0LC_0LD---_1LF0RA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LE_1LF0RC_0RD---_1RF0LA_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_01 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RG_1LB1LE_---0LF_1LA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LG_1RB1RE_---0RF_1RA0RD_1RD1LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LE_0RG0RE_1LD1LF_1RE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RE_0LG0LE_1RD1RF_1LE1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6815_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD1LF_1RE0LA_---1RF_1LD0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD1RF_1LE0RA_---1LF_1RD0LG_0LB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_04 : ~halts (TM_from_str "1RB1LA_0LC1RC_---1RD_1RE0LG_0RF0RE_1LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LC_---1LD_1LE0RG_0LF0LE_1RG1LF_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_05 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RF0LD_1LE1LG_0RB1RB_1LA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1LF0RD_1RE1RG_0LB1LB_1RA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_06 : ~halts (TM_from_str "1RB1LA_0LC1RF_0RD0RC_1LE1RD_1RA0LA_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_0LD0LC_1RE1LD_1LA0RA_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_07 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LG1RD_1RE0LG_1LF0RC_---0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1RG1LD_1LE0RG_1RF0LC_---0LG_0LA1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_08 : ~halts (TM_from_str "1RB1LA_0RC0LE_0LD1LG_1LB0LC_1RA1RF_0RG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_0RD1RG_1RB0RC_1LA1LF_0LG---_0LE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_09 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD1RA_1RE1RG_0RD1LF_0RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1RD1LA_1LE1LG_0LD1RF_0LB0RA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_10 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0LG_1LD1LE_1RF1LB_---0RG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0RG_1RD1RE_1LF1RB_---0LG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_11 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0LG_1LD1LE_1RF1LB_---0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0RG_1RD1RE_1LF1RB_---0LG_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6815_12 : ~halts (TM_from_str "1RB1LA_0RC0LG_0RD1RE_0RE1RD_1LF0RE_0LG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_0LD1LE_0LE1LD_1RF0LE_0RG---_1RG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6815_13 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LC1LD_1RE1LF_0RB1RE_---0LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RC1RD_1LE1RF_0LB1LE_---0RG_0RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_14 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RD_0LE1LF_1RA1RC_1RC1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LD_0RE1RF_1LA1LC_1LC1RB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RF_1LE---_0LA0LB_1RA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LB_1RD0LF_1RE---_0RA0RB_1LA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_16 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0LA_1RE1LG_1LC1RE_0RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0RA_1LE1RG_1RC1LE_0LG1LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_17 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0RE0RD_1LF1RE_1LA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD0RF_0LE0LD_1RF1LE_1RA0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_18 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LF0LD_0LE1LA_1LF0LG_1RE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RF0RD_0RE1RA_1RF0RG_1LE1RC_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_19 : ~halts (TM_from_str "1RB1LA_1LC1LF_---1RD_1RA1RE_1LF1RG_1RC0LA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_---1LD_1LA1LE_1RF1LG_1LC0RA_0RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_20 : ~halts (TM_from_str "1RB1LA_1LC1RD_---0RA_1LE0LG_1LF1LE_1RG0LD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_---0LA_1RE0RG_1RF1RE_1LG0RD_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6815_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_0RF0LA_1RG1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_0LF0RA_1LG1LF_0RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_22 : ~halts (TM_from_str "1RB1LA_1RC0RE_0RD0LG_1LA0LB_0RF1LB_1LF1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_0LD0RG_1RA0RB_0LF1RB_1RF1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_23 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0LE_0LE0RE_1RA1LC_0RG0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0RE_0RE0LE_1LA1RC_0LG0LD_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6815_24 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0LA_1RE1RB_0LF1LG_1LC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0RA_1LE1LB_0RF1RG_1RC0LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
