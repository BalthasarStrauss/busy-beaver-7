(* CTL7D_315.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 315) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_315_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_0RD1LE_1LA1RA_0LA0LF_0LG1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0LD1RE_1RA1LA_0RA0RF_0RG1LC_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0LC0RA_1RF0RE_1RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0RC0LA_1LF0LE_1LG0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_1LF1LE_0RF0LD_1RB1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_1RF1RE_0LF0RD_1LB1LC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1LA1RD_1RG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE1RC_1RA1LD_1LG0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LA_1RF0RE_1LC1RA_0LC---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RA_1LF0LE_1RC1LA_0RC---_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_05 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD1RE_1RB1LA_0RF0RD_1RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD1LE_1LB1RA_0LF0LD_1LG0LB_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_06 : ~halts (TM_from_str "1RB0LD_0LC---_1RE1RD_1RC1LE_1RF0LA_1RG0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LE1LD_1LC1RE_1LF0RA_1LG0LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_07 : ~halts (TM_from_str "1RB0LD_0LC0LE_1RA1RD_1LB1RG_1LF1RG_0RD0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RE_1LA1LD_1RB1LG_1RF1LG_0LD0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LD1LB_1LA0RB_1RF0RA_1RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_0RD1RB_1RA0LB_1LF0LA_1LD1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1LB1LA_1RF1RG_---1LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RA0LD_1RB1RA_1LF1LG_---1RE_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD1RC_1LF1LE_1RC1LA_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD1LC_1RF1RE_1LC1RA_1LD0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_11 : ~halts (TM_from_str "1RB0LD_0LC0RF_0LD1LB_0LE1LE_1LA0LC_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_0RD1RB_0RE1RE_1RA0RC_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_12 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LG1RD_1LE0LF_1LA1LE_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RG1LD_1RE0RF_1RA1RE_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_13 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LE1LD_1LA1LF_0RB1RF_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RE1RD_1RA1RF_0LB1LF_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_14 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1RE1LF_0RG0LA_1RD1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1LE1RF_0LG0RA_1LD1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_315_15 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RA_1LE0LC_0LA1LB_0RG1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LA_1RE0RC_0RA1RB_0LG1RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_16 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RF_0LE1LG_0LA1LF_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LF_0RE1RG_0RA1RF_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_17 : ~halts (TM_from_str "1RB0LD_0RC0RA_0RD---_1RE0LG_0RF0RA_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_0LD---_1LE0RG_0LF0LA_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_18 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1RE_1LE0RF_0RD0LF_1LA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1LE_1RE0LF_0LD0RF_1RA0RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_315_19 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LB_0LG1LF_0LA---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RB_0RG1RF_0RA---_1RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_20 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1LD_1RE0LG_1LF0LB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD1RD_1LE0RG_1RF0RB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RF0LE_0RG1LF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LF0RE_0LG1RF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LA0LA_1RB1RF_1LE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RA0RA_1LB1LF_1RE0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LA_0RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RA_0LG0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_315_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LA_1LE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RA_1RE1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
