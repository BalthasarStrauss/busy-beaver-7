(* CTL7D_532.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 532) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_1RE0LD_1RE0RF_1RA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_1LE0RD_1LE0LF_1LA1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE1LD_1LC0LC_1RA0LE_0LG0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE1RD_1RC0RC_1LA0RE_0RG0LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LF0LD_0RE1LG_1LC---_1RA0RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RF0RD_0LE1RG_1RC---_1LA0LG_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0RE1LC_0RB---_1RA1RB_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RG0RD_0LE1RC_0LB---_1LA1LB_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LC0LG_0LE1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RC0RG_0RE1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LC1RB_0LE1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RC1LB_0RE1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE0LG_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE0RG_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1LC_1LB0LF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1RC_1RB0RF_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1LC_1LB1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1RC_1RB1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1LC_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1RC_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1RB_1LB0LF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1LB_1RB0RF_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LE1RB_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RE1LB_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE0LG_1LB---_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE0RG_1RB---_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE0LG_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE0RG_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1LC_1LB---_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1RC_1RB---_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_15 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1LC_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1RC_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1LF_1LB---_0RG0LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1RF_1RB---_0LG0RF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1RB_1LB---_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1LB_1RB---_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1RB_1RD1LB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1LB_1LD1RB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF0LD_0LE1RD_1LB1RB_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF0RD_0RE1LD_1RB1LB_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RF1LD_1RE1LD_1LB0LE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LF1RD_1LE1RD_1RB0RE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_21 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_0LF1RB_---1RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_0RF1LB_---1LG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_532_22 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_1LF0RC_---1RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_1RF0LC_---1LA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_532_23 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RE0LD_0LB0LD_0RA0LF_1RD---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0LE0RD_0RB0RD_0LA0RF_1LD---_1LC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_532_24 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RE0LD_0LB0LD_0RA0LF_1RD---_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0LE0RD_0RB0RD_0LA0RF_1LD---_1LC1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
