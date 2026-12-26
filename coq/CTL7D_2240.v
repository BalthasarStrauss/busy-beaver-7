(* CTL7D_2240.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2240) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_00 : ~halts (TM_from_str "1RB0RE_0RC0LC_1RD1LF_0RE---_1LF1RG_0LC0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RC_1LD1RF_0LE---_1RF1LG_0RC0RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2240_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1LE_1LB0LD_1RF0RG_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1LD1RE_1RB0RD_1LF0LG_1LA0LF_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1RA1LC_1LF1RA_1LG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0RE_1LA1RC_1RF1LA_1RG0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_03 : ~halts (TM_from_str "1RB0RE_0RC0RD_1RD1RG_1LE0LF_1RA0LD_1LD0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1LD1LG_1RE0RF_1LA0RD_1RD0RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_04 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD1RA_0LD0LE_1RA0LF_1LE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD1LA_0RD0RE_1LA0RF_1RE1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_05 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LC0LD_1LE0LF_1RA1LE_0RB0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RC0RD_1RE0RF_1LA1RE_0LB0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_06 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD---_1LE0LG_1RF0LF_1LD0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_0RD---_1RE0RG_1LF0RF_1RD0LA_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_07 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD1RG_1LA0RG_---1LF_0LB0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD1LG_1RA0LG_---1RF_0RB0RD_0LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_08 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1LD_1LE0LC_1RA0LD_1RG---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD1RD_1RE0RC_1LA0RD_1LG---_0LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_09 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD1LF_0LE0RA_---1LF_1RG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1LD1RF_0RE0LA_---1RF_1LG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_10 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LD_0RE1LG_1LF1RD_0LA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD0RD_0LE1RG_1RF1LD_0RA1RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_11 : ~halts (TM_from_str "1RB0RE_1LB1RC_---1RD_0LA0RA_1LF0LA_1LG1RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_---1LD_0RA0LA_1RF0RA_1RG1LG_1RD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2240_12 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RA0LF_1LC1RD_0RC0LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RC_1LA0RF_1RC1LD_0LC0RG_1LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_13 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LE1LD_0LB---_1RF0LG_0RA1RE_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0RE1RD_0RB---_1LF0RG_0LA1LE_1RE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_14 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0LB_1RA1RD_1RF0RC_1RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0RB_1LA1LD_1LF0LC_1LC1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_15 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_0LB0LD_1RC0RF_1RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_0RB0RD_1LC0LF_1LA---_1LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB0LG_1RF0LB_1LF1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB0RG_1LF0RB_1RF1LB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2240_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG0LD_1LA1RC_1LC1RF_1LC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG0RD_1RA1LC_1RC1LF_1RC---_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2240_18 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LC_1RA0LC_1RB0RF_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RC_1LA0RC_1LB0LF_0LA0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_19 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD1LD_1RA0LF_0RG1RF_1RD0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD1RD_1LA0RF_0LG1LF_1LD0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_20 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LG0LD_0RA1LF_1RA0LF_1LE0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RG0RD_0LA1RF_1LA0RF_1RE0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_21 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE1LD_1RA0LF_0RG0LD_1RC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0LE1RD_1LA0RF_0LG0RD_1LC0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_22 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA0LD_1LD0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD0RD_1RE0RF_1LA0RD_1RD0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LE0LD_0LB---_1RF0LB_0RG0RA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RE0RD_0RB---_1LF0RB_0LG0LA_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2240_24 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD0LB_0RE0LB_1RF1RG_1RC1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD0RB_0LE0RB_1LF1LG_1LC1LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
