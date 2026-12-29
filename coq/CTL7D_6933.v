(* CTL7D_6933.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6933) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_00 : ~halts (TM_from_str "1RB1LA_0LC0RD_---1LA_0RE0LB_1LE1LF_1RG1LB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_---1RA_0LE0RB_1RE1RF_1LG1RB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_01 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RB_1RE---_1LF1RG_0LA0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD1LB_1LE---_1RF1LG_0RA0RF_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_02 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD0RF_1RE0RB_1LA0RD_0RG0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1RD0LF_1LE0LB_1RA0LD_0LG0RA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_03 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LC1LD_1RE0LF_0RB1RE_---0LA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RC1RD_1LE0RF_0LB1LE_---0RA_0RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_04 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LC1LD_1RE1LF_0RB1RE_---0RB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RC1RD_1LE1RF_0LB1LE_---0LB_0RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_05 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RF_1LE1LB_1RE1LD_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD1LF_1RE1RB_1LE1RD_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1LA0LG_1LF1RE_0RG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1RA0RG_1RF1LE_0LG1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_07 : ~halts (TM_from_str "1RB1LA_1LC0LG_1RD1RC_0RE0RC_0LF0LB_0LA---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1LD1LC_0LE0LC_0RF0RB_0RA---_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RB_0LA1LC_0LG0RF_0RB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LB_0RA1RC_0RG0LF_0LB1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_09 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LF0RD_0RA1RE_1RD0LE_0LG---_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_0RF0LD_0LA1LE_1LD0RE_0RG---_0LG0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_10 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD0LB_1LE1LD_1RF0LC_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD0RB_1RE1RD_1LF0RC_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LF_1LA0LG_0RF1RC_0RA1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RF_1RA0RG_0LF1LC_0LA1LD_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_12 : ~halts (TM_from_str "1RB1LC_0RC0RB_1RD1RG_1LA0LE_1RC0RF_0LD---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1LD1LG_1RA0RE_1LC0LF_0RD---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RD_1LA0LG_---1RF_1RB1LG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LD_1RA0RG_---1LF_1LB1RG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_14 : ~halts (TM_from_str "1RB1LC_1LA---_1RC0RD_0RE1LE_0LA1RF_1RE1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LC0LD_0LE1RE_0RA1LF_1LE1LG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_15 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD0LD_0LB1LE_---1RF_1RG1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD0RD_0RB1RE_---1LF_1LG1LC_1RA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_16 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LD_1LA1RD_0LC0RF_0RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RD_1RA1LD_0RC0LF_0LG0LB_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_17 : ~halts (TM_from_str "1RB1LC_1LB1LA_0RD0LF_1LB1RE_1RC1RE_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RA_0LD0RF_1RB1LE_1LC1LE_---0RG_1LC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_18 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LD0RA_1RE0RA_0LA0LF_---1LE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_1RD0LA_1LE0LA_0RA0RF_---1RE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_19 : ~halts (TM_from_str "1RB1LC_1RC1RB_0RD0LF_1LE0RE_1LE1LA_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_0LD0RF_1RE0LE_1RE1RA_---0RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_20 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RD1LC_---0RE_0RF0LB_1LF1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1LD1RC_---0LE_0LF0RB_1RF1RA_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_21 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA0LD_1RE0LC_1LD0LA_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA0RD_1LE0RC_1RD0RA_0LF0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_22 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RC_1LB0LE_1RF1LF_1LB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LC_1RB0RE_1LF1RF_1RB0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6933_23 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD---_0LE0RG_0RA1LF_1LE0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD---_0RE0LG_0LA1RF_1RE0RE_0LF1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6933_24 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RD_1LA1LF_---0LD_0LA1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LD_1RA1RF_---0RD_0RA1LG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
