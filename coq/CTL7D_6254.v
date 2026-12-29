(* CTL7D_6254.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6254) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_00 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA0LA_1LF1RE_1RD1LG_---1LE_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA0RA_1RF1LE_1LD1RG_---1RE_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_01 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD---_0LD1RA_1LE0RF_0RB1RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD---_0RD1LA_1RE0LF_0LB1LG_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB1LE_1LG0RD_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB1RE_1RG0LD_0RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_---0RG_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---1LG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_---1RG_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6254_05 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LA0LD_1RA0LE_1LD0LE_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0RA0RD_1LA0RE_1RD0RE_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RB0LD_1LE0LC_1LF0RG_1RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LB0RD_1RE0RC_1RF0LG_1LA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LG_0LC0RE_1RD0RF_0RE0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RG_0RC0LE_1LD0LF_0LE0LC_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1RA_1LE1LD_0RA0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD1LA_1RE1RD_0LA0RE_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_09 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LE1RD_0RB1RD_1LF0LF_0RD1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RE1LD_0LB1LD_1RF0RF_0LD1RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_10 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LA_1LE1LD_1LF0RB_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD0RA_1RE1RD_1RF0LB_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_11 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_1RE0LE_1LE0LF_0LF1RC_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_1LE0RE_1RE0RF_0RF1LC_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE1LF_1RB1LA_1LG0LC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE1RF_1LB1RA_1RG0RC_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_13 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0LA_1LE0RC_1LF1LE_0LB1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0RA_1RE0LC_1RF1RE_0RB1LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_14 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_1RA0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_1LA0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_15 : ~halts (TM_from_str "1RB1LB_0RC1LA_0RD0LB_0RE1RG_1LF0LA_0LE---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_0LD0RB_0LE1LG_1RF0RA_0RE---_1LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_16 : ~halts (TM_from_str "1RB1LB_1LC1LF_1LD1RD_0LG1RE_1RF0RE_1LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_1RD1LD_0RG1LE_1LF0LE_1RA0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_17 : ~halts (TM_from_str "1RB1LB_1LC1RE_---0LD_0LE0LF_1RA0RG_0RE0LC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---0RD_0RE0RF_1LA0LG_0LE0RC_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_18 : ~halts (TM_from_str "1RB1LC_0LB1RC_1RD0LE_0RE1LG_0RF0RD_1LB---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_1LD0RE_0LE1RG_0LF0LD_1RB---_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_19 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LE0RD_0RB1RF_0LA0LE_1RD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1RE0LD_0LB1LF_0RA0RE_1LD0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_1RD0RE_1LF1RE_1LA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB---_1LD0LE_1RF1LE_1RA1RG_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_21 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_0RG1RB_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LD_---0LB_0LG1LB_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_22 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_0RB0RE_0LF1LE_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_0LB0LE_0RF1RE_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_23 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RB_1LE1LD_0RC0LA_1RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LB_1RE1RD_0LC0RA_1LC0LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6254_24 : ~halts (TM_from_str "1RB1LD_0RC0RD_0RD---_1RE0RB_1LF1LA_1LG0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_0LD---_1LE0LB_1RF1RA_1RG0LF_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
