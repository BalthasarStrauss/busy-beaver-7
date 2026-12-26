(* CTL7D_2255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LE0LE_1RF0LD_1LF0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RE0RE_1LF0RD_1RF0LG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LA_1RE0RG_1RF0LC_1LC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RA_1LE0LG_1LF0RC_1RC0LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_03 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_0RE0LF_1LG1LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_0LE0RF_1RG1RD_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RA_0LA0LA_0RB0LC_0LB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LA_0RA0RA_0LB0RC_0RB1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0LA---_1RF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0RA---_1LF0RA_1LA1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2255_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0RE---_1LF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0LE---_1RF0LG_0RA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_07 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RA_1LA0LF_0LD1LE_1RC0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LA_1RA0RF_0RD1RE_1LC0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_08 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RA1LA_1LF0LD_---1RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LC_0LA1RA_1RF0RD_---1LG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_1RA---_1LF0LF_1RA0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_1LA---_1RF0RF_1LA0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1RB0LF_1LG1LD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1LB0RF_1RG1RD_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RF_0LA1RG_1LB0LD_---1RE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LF_0RA1LG_1RB0RD_---1LE_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_12 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_0LE0RD_0LA0LF_1LC---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_0RE0LD_0RA0RF_1RC---_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_13 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE0RA_1LA0LD_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE0LA_1RA0RD_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2255_14 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LE1LD_0LA0LB_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RE1RD_0RA0RB_1LG0LA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_15 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LA_1LA0RE_1LF0LC_0RD---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RA_1RA0LE_1RF0RC_0LD---_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_16 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RF_0LE---_1LB0LE_0LA0RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1LF_0RE---_1RB0RE_0RA0LG_1LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_17 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_1LA0RB_0LC0LG_0LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_1RA0LB_0RC0RG_0RD1LB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_18 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LB0LE_0LA0RF_---1RG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RB0RE_0RA0LF_---1LG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_19 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LD0LF_1LG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RD0RF_1RG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_20 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA1LD_0LD0LG_---0RE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LF_1RA1RD_0RD0RG_---0LE_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA---_1RB0LF_1LG1LD_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LA_0RA---_1LB0RF_1RG1RD_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA1LF_0RD0LG_0LD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA1RF_0LD0RG_0RD1RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_0LA1LF_1RA1LA_1LC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_0RA1RF_1LA1RA_1RC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2255_24 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RB_1LA1LD_0LF1LG_0RA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LB_1RA1RD_0RF1RG_0LA1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
