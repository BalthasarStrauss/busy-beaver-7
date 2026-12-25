(* CTL7D_112.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 112) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_00 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE0LF_1LC1LB_---1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE0RF_1RC1RB_---1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_01 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE0LF_1LC1LB_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE0RF_1RC1RB_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_02 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE0LF_1LC1LB_0RF1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE0RF_1RC1RB_0LF1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_03 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE0RF_1LC1LB_0LA---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE0LF_1RC1RB_0RA---_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_04 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1LF_1LC1LB_0RC1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1RF_1RC1RB_0LC1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_05 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RB_1LC1RF_0LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LB_1RC1LF_0RF1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_06 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RB_1LF1LB_1RD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LB_1RF1RB_1LD0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_07 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_0LF1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_0RF1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_08 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_0LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_0RG---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_09 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LE_1RE1RF_1LC1LB_1LD0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RE_1LE1LF_1RC1RB_1RD0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_10 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_0LE1RB_1RF1RE_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_0RE1LB_1LF1LE_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_11 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1LD1RE_0RC1RF_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1RD1LE_0LC1LF_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_12 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0LF_1RE1RB_1LC0RF_1LC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0RF_1LE1LB_1RC0LF_1RC1RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_13 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD0LF_1LE1LC_1RC0LE_1RA1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD0RF_1RE1RC_1LC0RE_1LA1RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_112_14 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1LC_1RE1RA_1RF---_1LC0RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1RC_1LE1LA_1LF---_1RC0LG_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_112_15 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1LC_1RE1RA_1RF---_1LC0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1RC_1LE1LA_1LF---_1RC0LG_1LE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_112_16 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD1LC_1RE1RA_1RF---_1LC1LD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_0RD1RC_1LE1LA_1LF---_1RC1RD_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_17 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD---_1RE0RA_1LF0LE_0LB1LF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1LD---_1LE0LA_1RF0RE_0RB1RF_0LF0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_18 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LB0LD_1LE1LC_0RF0LD_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RB0RD_1RE1RC_0LF0RD_1LA1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_19 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LB0LD_1LE1LC_0RF0LD_1RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RB0RD_1RE1RC_0LF0RD_1LA1LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_20 : ~halts (TM_from_str "1RB0RG_0RC0LD_0LD1LF_1LE0LE_1LB1LC_1RG---_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_0RD1RF_1RE0RE_1RB1RC_1LG---_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_21 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RF_0LA1LE_1RD1LD_---1RA_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LF_0RA1RE_1LD1RD_---1LA_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_22 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LA1RG_0LF1LE_1LD1LD_1RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1RA1LG_0RF1RE_1RD1RD_1LB1RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_23 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RA_1LB0LA_0LF1LE_0LD1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0LA_1RB0RA_0RF1RE_0RD1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_24 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD---_1LE1LD_1RA0LF_1LD0RF_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0RD---_1RE1RD_1LA0RF_1RD0LF_1LE0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
