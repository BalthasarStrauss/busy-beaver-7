(* CTL7D_3473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1LD_0RD0LE_1LF1LD_0RG0LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_---1RD_0LD0RE_1RF1RD_0LG0RB_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_0LE---_0RB1LE_1LA1RA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_0RE---_0LB1RE_1RA1LA_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LC1LA_1RF0RE_0RD0RB_1RB---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RC1RA_1LF0LE_0LD0LB_1LB---_0RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LB_0LA1RF_0RG1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RB_0RA1LF_0LG1LE_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1RD_1LE1LD_0RB1LA_1RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1LD_1RE1RD_0LB1RA_1LD---_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_06 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_0RC1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_0LC1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LF1LD_0LE1RG_1LA1LE_0RB1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RF1RD_0RE1LG_1RA1RE_0LB1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_08 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RF_1LE1LD_1LB1LF_1RA0LA_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LF_1RE1RD_1RB1RF_1LA0RA_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_09 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1LF_1LE1RB_---1LC_0LA0RB_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD1RF_1RE1LB_---1RC_0RA0LB_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1RE_1RF1LE_1RA0LD_0RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD1LE_1LF1RE_1LA0RD_0LC0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LG_1RE---_1RF0RE_1LC1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0RG_1LE---_1LF0LE_1RC1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_12 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RF_1LE0LE_1LA0LD_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD0LF_1RE0RE_1RA0RD_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RB1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LB1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RG_1RE1RG_1LF1RA_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LG_1LE1LG_1RF1LA_1LA0RF_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG0LE_---1LF_1RE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG0RE_---1RF_1LE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_16 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LE_1LE0RA_0LF0LE_0RA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1RE_1RE0LA_0RF0RE_0LA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_0LE1LG_1RC---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_0RE1RG_1LC---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_18 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RF_1LE1RG_1RD0LF_1RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0LF_1RE1LG_1LD0RF_1LA0RE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RE0RC_0RA---_1LG1LB_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LE0LC_0LA---_1RG1RB_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_20 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC0LE_0LF1LG_0LD0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC0RE_0RF1RG_0RD0RE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_21 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_22 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3473_23 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RD_0LB0LE_1RF0LD_1RA---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0LD_0RB0RE_1LF0RD_1LA---_0LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3473_24 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE1LF_1RC1LD_1RF0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE1RF_1LC1RD_1LF0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
