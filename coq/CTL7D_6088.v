(* CTL7D_6088.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6088) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD1LA_1RE0RE_0RF1LG_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_0RD1RA_1LE0LE_0LF1RG_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RC1RE_0RF0LG_1RD---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB1RA_0LC1LE_0LF0RG_1LD---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_02 : ~halts (TM_from_str "1RB0LF_0LC1RA_---0RD_0LE1RE_1LA0RB_0RD1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_---0LD_0RE1LE_1RA0LB_0LD1RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD1RC_1LB0LE_---1LF_0LG1RF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD1LC_1RB0RE_---1RF_0RG1LF_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1RA_1LE0RA_1LA1LF_1LB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1LA_1RE0LA_1RA1RF_1RB1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE0RE_1LF0LC_0RG---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE0LE_1RF0RC_0LG---_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_06 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RC_0RB1LE_0LA0LD_0RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD1LC_0LB1RE_0RA0RD_0LB0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_07 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD---_1LE1LA_0LD1RF_0RB0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD---_1RE1RA_0RD1LF_0LB0LG_1RD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RC_1LE1LF_1LG0LA_0RA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD1LC_1RE1RF_1RG0RA_0LA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_1RB0LC_1RA0LG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_1RE1RA_1LB0RC_1LA0RG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RF0LG_---1RA_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LF0RG_---1LA_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LD_0RB1LA_1RB0RE_1LE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RD_0LB1RA_1LB0LE_1RE0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LA---_0RB1LA_1LG0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0LC_1RA---_0LB1RA_1RG0RE_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_0RD1LA_1RA0RF_0LE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_0LD1RA_1LA0LF_0RE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF0LD_0RD1LA_1RA0RG_1RB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LF0RD_0LD1RA_1LA0LG_1LB1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6088_15 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD1LB_1RE0RD_1LA0RE_1LG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD1RB_1LE0LD_1RA0LE_1RG0RF_0LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_16 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RE1LA_1RA0RC_1RD---_0RA0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LE1RA_1LA0LC_1LD---_0LA0RG_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE0LD_0RB1RB_0LG1LA_0RD1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LE0RD_0LB1LB_0RG1RA_0LD1RE_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6088_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RE0LD_0RB1RB_1LF1LA_0RG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LE0RD_0LB1LB_1RF1RA_0LG1RE_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_19 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD0RG_0RA0RE_1RA1RF_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RD0LG_0LA0LE_1LA1LF_1RA0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_1LE1LD_1RF0LA_0LD1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_1RE1RD_1LF0RA_0RD1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_1LG0LE_1LA0RE_0LC0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RE_1RG0RE_1RA0LE_0RC0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1LA_0RA0LE_0RE1LF_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1RA_0LA0RE_0LE1RF_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RA1LE_0LG1LC_0RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LA1RE_0RG1RC_0LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6088_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RB_0RA1LE_1LG1LC_0RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LB_0LA1RE_1RG1RC_0LA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
