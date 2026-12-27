(* CTL7D_3091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3091) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_1LE---_1LG0RF_1LC0LF_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LB_1RE---_1RG0LF_1RC0RF_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1RE1RC_1LF1RB_0LC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_1LE1LC_1RF1LB_0RC0LA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RB_1LA1LD_1LF---_1LG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LB_1RA1RD_1RF---_1RG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RF_1RE0RA_1LA0LE_---1RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LF_1LE0LA_1RA0RE_---1LG_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA1RG_1LA---_1RF0LA_---1RC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RA1LG_1RA---_1LF0RA_---1LC_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_05 : ~halts (TM_from_str "1RB1LE_1LC---_1RE1LD_0LC0RG_0RF0RA_1RG0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LE1RD_0RC0LG_0LF0LA_1LG0LG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3091_06 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RD1LB_1RF1RE_1RA0RD_1RE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LD1RB_1LF1LE_1LA0LD_1LE1LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_07 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD0LB_0RF0RE_1RD1RG_1LB---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD0RB_0LF0LE_1LD1LG_1RB---_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD0LG_0RC0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD0RG_0LC0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3091_09 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LD1LC_0RE0LA_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1RD1RC_0LE0RA_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_10 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LG1RD_0RF0LE_1LA0RD_1RE0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RG1LD_0LF0RE_1RA0LD_1LE0RG_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_11 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_0LG0RB_0LC0LF_---0LA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1LD_0RG0LB_0RC0RF_---0RA_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3091_12 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RG1LD_0RA0LA_1LF1RB_1RE0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_0LG1RD_0LA0RA_1RF1LB_1LE0RE_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LD_0RA1RF_0LF0LE_1RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RD_0LA1LF_0RF0RE_1LA0RG_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LD0LC_1RA0LD_1RE1RF_0RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RD0RC_1LA0RD_1LE1LF_0LG0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG1LA_0RF1RA_1RE0LC_---1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RG1RA_0LF1LA_1LE0RC_---1LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_17 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0LC_0LA1RA_1RF0LE_0LF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0RC_0RA1LA_1LF0RE_0RF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_18 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RF0LA_0LB0LD_1RG0RC_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_1LF0RA_0RB0RD_1LG0LC_1RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_19 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_---0LA_1RB0LF_1LG0LD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LB_---0RA_1LB0RF_1RG0RD_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_20 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RA_1LC1RF_1LD1LA_---0RG_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LA_1RC1LF_1RD1RA_---0LG_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_21 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0LG_0LA0RE_1LG1LF_0LC---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0RG_0RA0LE_1RG1RF_0RC---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_22 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD0RG_1LE0LA_1LA0LD_---1RB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD0LG_1RE0RA_1RA0RD_---1LB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3091_23 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RB_1LE0RF_0LA1LD_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LB_1RE0LF_0RA1RD_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3091_24 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_1RB0LA_1LB1LG_0LC0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_1LB0RA_1RB1RG_0RC0LD_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
