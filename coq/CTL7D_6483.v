(* CTL7D_6483.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_00 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LB_1LB0RA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RB_1RB0LA_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_01 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LD_1LB0RA_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RD_1RB0LA_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_02 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE1RG_1LC0LA_0RB1RG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE1LG_1RC0RA_0LB1LG_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_03 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RG_1RE0RG_0LE1LF_1LC0LA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LG_1LE0LG_0RE1RF_1RC0RA_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LE1RB_1LF1RC_1LC0LA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_0RE1LB_1RF1LC_1RC0RA_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0RD_0LE0RE_1LE1LA_1LG0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC0LD_0RE0LE_1RE1RA_1RG0LB_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RF_1LE0RF_1LC0LA_0RB1RF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LF_1RE0LF_1RC0RA_0LB1LF_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_07 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RF_1LE1RG_1LC0LA_0RB1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD0LF_1RE1LG_1RC0RA_0LB1LF_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_08 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LA_1LE0RB_0RB0LF_0LG1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RA_1RE0LB_0LB0RF_0RG1RF_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_1LE0LE_0LF0LC_1RB1RD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_1RE0RE_0RF0RC_1LB1LD_0LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_10 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1RD_1RC0RE_1LF1LG_0LG1LD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LB1LD_1LC0LE_1RF1RG_0RG1RD_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1RA1LE_0LD0LF_1RG1LC_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_1LA1RE_0RD0RF_1LG1RC_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0RF0LE_1LA1RB_0LG0RB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LC_0LF0RE_1RA1LB_0RG0LB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1LG0LE_1LA1RB_0RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_1RG0RE_1RA1LB_0LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LE0RE_1LF0RG_0RF1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1RE0LE_1RF0LG_0LF1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_15 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_0RF1LC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_0LF1RC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_16 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RA_1LE1RE_0LF0RG_1RB0LE_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LA_1RE1LE_0RF0LG_1LB0RE_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_17 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RA1LE_1LB0LC_1LC0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LA1RE_1RB0RC_1RC0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_18 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD0LF_1LA0RE_0RC0RE_1LF0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD0RF_1RA0LE_0LC0LE_1RF0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6483_19 : ~halts (TM_from_str "1RB0LB_0LC---_1RD1LC_1LG0RE_1RF1RD_1LD1RF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_1LD1RC_1RG0LE_1LF1LD_1RD1LF_0RA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6483_20 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_21 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LA---_1RE0LG_1LA0RF_0RD0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0RA---_1LE0RG_1RA0LF_0LD0LF_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6483_22 : ~halts (TM_from_str "1RB0LC_0LC0RD_---0RD_1LE1LB_0RF0LG_1RD1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---0LD_1RE1RB_0LF0RG_1LD1LF_0RA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_23 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6483_24 : ~halts (TM_from_str "1RB0LC_1LC---_0RD0LD_0RE0LF_1LB1RG_1RD0RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LD0RD_0LE0RF_1RB1LG_1LD0LE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
