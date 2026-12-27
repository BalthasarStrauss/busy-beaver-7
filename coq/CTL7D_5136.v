(* CTL7D_5136.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5136) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5136_00 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RE_0LA0LC_1LC1RA_1RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LE_0RA0RC_1RC1LA_1LB1LG_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5136_01 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD---_0LE1RA_1LF0LC_1RA1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD---_0RE1LA_1RF0RC_1LA1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5136_02 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD---_0LE1RB_1LF0LC_1RA1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1RD---_0RE1LB_1RF0RC_1LA1RC_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RA1LD_1RE0LC_1RA0LE_1LA0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LA1RD_1LE0RC_1LA0RE_1RA0LC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5136_04 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_0LE1RA_1LF1RE_0LA1LD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LC_0RE1LA_1RF1LE_0RA1RD_1RE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LG0LE_0LC1LF_0LD---_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0RD0LA_1RG0RE_0RC1RF_0RD---_1RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RF_1LE0LB_1RF1LB_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LF_1RE0RB_1LF1RB_1LB0LA_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0LA0LF_0LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0RA0RF_0RD0LA_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0LA0LF_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0RA0RF_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB---_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RA_0LF0RE_0LA1RD_0LE1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LA_0RF0LE_0RA1LD_0RE1RF_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0LA_1LF1LE_---1LC_0LG0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0RA_1RF1RE_---1RC_0RG0LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD0LA_1LE1RA_0LF---_1LG1LF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0LD0RA_1RE1LA_0RF---_1RG1RF_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD0LF_---0LB_1LC1RA_1RG1LC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD0RF_---0RB_1RC1LA_1LG1RC_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_14 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0RA_1LA0RF_---0LF_0LA0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0LA_1RA0LF_---0RF_0RA0RG_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_15 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LA0RA_1LE0RF_0LB1LC_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RA0LA_1RE0LF_0RB1RC_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1RD_0LB1LE_0RG1RB_1LD0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1LD_0RB1RE_0LG1LB_1RD0LE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LE1LD_0LC1LC_1LF1LC_1RA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RE1RD_0RC1RC_1RF1RC_1LA1LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_18 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LA1RD_0RE1LE_0LF1RB_1LG0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_0RA1LD_0LE1RE_0RF1LB_1RG0LD_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD1LB_0RF0LE_1LC0LE_0RA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD1RB_0LF0RE_1RC0RE_0LA1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_20 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0LC_1LE1LB_0RF0LC_0RA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0RC_1RE1RB_0LF0RC_0LA1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_21 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LF0RF_0RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RF0LF_0LG0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_22 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE0RC_1LF0RF_1RD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE0LC_1RF0LF_1LD0RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_23 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0RF_1RE1RA_1LC0LE_1RD1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD0LF_1LE1LA_1RC0RE_1LD1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5136_24 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG1LD_1RE0RF_1LA0RD_0RB1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG1RD_1LE0LF_1RA0LD_0LB1RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
