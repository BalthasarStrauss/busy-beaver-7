(* CTL7D_1420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_1LD0RF_1LF0LE_0LC1LB_1RC1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RC_1RD0LF_1RF0RE_0RC1RB_1LC1RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_01 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD0LA_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD0RA_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_02 : ~halts (TM_from_str "1RB1RB_1RC0LD_1RD1RC_1LE0RG_1RD0LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1LD1LC_1RE0LG_1LD0RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1420_03 : ~halts (TM_from_str "1RB1RB_1RC0LE_0LD0RG_1RA1LD_---1LF_1RD0LB_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_0RD0LG_1LA1RD_---1RF_1LD0RB_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_04 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD1RA_0LD1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD1LA_0RD1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1420_05 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RD_1RA0LE_0LG1LB_1LB1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LD_1LA0RE_0RG1RB_1RB1RD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LB_---1LE_1LF1LE_0RG0LC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RB_---1RE_1RF1RE_0LG0RC_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LG0LD_1RD1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RG0RD_1LD1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RC_1LF0LE_0LG0LD_1RB0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LC_1RF0RE_0RG0RD_1LB0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_09 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_0RA0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_0LA0RE_0RC0RF_1RE1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_10 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_0RA0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_0LA0RE_1RC0RF_1RE1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_11 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_0RB0LE_1LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_0LB0RE_1RC0RF_1RE0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD0LA_1LE0RG_1RB0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD0RA_1RE0LG_1LB0RF_1RE0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD0LA_1LE1RG_1RB0LF_1LE0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD0RA_1RE1LG_1LB0RF_1RE0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_14 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1RC_1LE0RG_1RB0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD1LC_1RE0LG_1LB0RF_1RE0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1420_15 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1RE_1LE1LG_1RA0RF_---1RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD1LE_1RE1RG_1LA0LF_---1LG_1RD0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_16 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1RG_1LE1RB_1LF0LE_1LA1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD1LG_1RE1LB_1RF0RE_1RA1RD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_17 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LF_0RA0LE_1RB0LB_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RF_0LA0RE_1LB0RB_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_18 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LF_0RA1LE_0LC1LA_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RF_0LA1RE_0RC1RA_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_19 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LF_0RA1LE_0LC1LC_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RF_0LA1RE_0RC1RC_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_20 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD1RF_0LA0LE_1LG1LC_1LE0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD1LF_0RA0RE_1RG1RC_1RE0LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_21 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RF_1RA0LE_1LC1LB_1LA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LD_1RD0LF_1LA0RE_1RC1RB_1RA0LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_22 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD1LE_0LE1LD_1RF0LG_1RA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LD_1RD1RE_0RE1RD_1LF0RG_1LA0LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_23 : ~halts (TM_from_str "1RB1RB_1RC0RD_1RD1RF_0LE1LB_0LB1LE_0RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LD_1LD1LF_0RE1RB_0RB1RE_0LG0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1420_24 : ~halts (TM_from_str "1RB1RB_1RC0RD_1RD1RF_0LE1LB_0LB1LE_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LD_1LD1LF_0RE1RB_0RB1RE_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
