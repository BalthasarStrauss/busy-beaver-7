(* CTL7D_5532.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5532) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_1LA1LE_0RA0LF_1RE0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_1RA1RE_0LA0RF_1LE0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_01 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LD1LA_0LC1LE_1LF0LG_1RF0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RD1RA_0RC1RE_1RF0RG_1LF0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_02 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE0LD_0RA0RD_0LC1LF_0LG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE0RD_0LA0LD_0RC1RF_0RG---_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_03 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_0RD1RA_0LC1LF_---1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_0LD1LA_0RC1RF_---1RG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF0RD_1RA1LE_1LD---_1LG0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RF0LD_1LA1RE_1RD---_1RG0RA_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_05 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RF1LD_1LE0LB_1LC0RA_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_0LF1RD_1RE0RB_1RC0LA_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_06 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD0RA_1LD0LE_1LF---_0RB1LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_0RD0LA_1RD0RE_1RF---_0LB1RG_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_07 : ~halts (TM_from_str "1RB1RC_0RC1LD_0RD1RA_1LD0LE_1LF0LG_1RE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_0LD1LA_1RD0RE_1RF0RG_1LE---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_08 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LF0RD_1RE1RD_1LB1RA_0RA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RF0LD_1LE1LD_1RB1LA_0LA0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_09 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0RC1LE_0LF1LD_1RE1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0LC1RE_0RF1RD_1LE1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_10 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1LE0LD_0RB0LB_1LG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1RE0RD_0LB0RB_1RG1LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1LA0LE_0LC0RA_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF1RD_1RA0RE_0RC0LA_1LG---_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_12 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_1LF1LE_0RF0LD_1LG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_1RF1RE_0LF0RD_1RG0LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_13 : ~halts (TM_from_str "1RB1RC_1LC1LB_1RG0RD_---1LE_0LF0LD_0RC1LF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1LG0LD_---1RE_0RF0RD_0LC1RF_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_14 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LF1RD_1LG1LE_0LA0RA_0RB0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RF1LD_1RG1RE_0RA0LA_0LB0RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_15 : ~halts (TM_from_str "1RB1RD_1LB0LC_1RA1LA_1LG1RE_0RF---_0RG0RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0RC_1LA1RA_1RG1LE_0LF---_0LG0LF_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_16 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE0RF_0RB0RD_1LG0RG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE0LF_0LB0LD_1RG0LG_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_17 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_0RG0RF_0RE0RD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_0LG0LF_0LE0LD_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_18 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RD0LB_1LG1RE_1LF0RE_0LF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LD0RB_1RG1LE_1RF0LE_0RF1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_19 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LC1RA_0RE1LB_1LE0RA_---0RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RC1LA_0LE1RB_1RE0LA_---0LG_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_20 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LB1RA_1LB0RD_0RF1LF_0RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RB1LA_1RB0LD_0LF1RF_0LA0RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA0RA_1LE1RA_0RC0LF_0LE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RA0LA_1RE1LA_0LC0RF_0RE0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_22 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_1RA0LE_0RB0LC_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RE_1LA0RE_0LB0RC_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5532_23 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LC_0RE0LC_1RF0RA_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RC_0LE0RC_1LF0LA_---1RG_0RE1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5532_24 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RG1RD_1LE0RC_1LF0RA_0RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_1LG1LD_1RE0LC_1RF0LA_0LG0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
