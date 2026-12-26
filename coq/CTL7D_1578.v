(* CTL7D_1578.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1578) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_---1RF_0RG0RC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_---1LF_0LG0LC_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_01 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_0LE1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_0RE1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_02 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_0RG1RF_0LA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_0LG1LF_0RA---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_03 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_0RG1RF_0LG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_0LG1LF_0RG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_04 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_0RG1RF_0RA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_0LG1LF_0LA---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_05 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LD_0LG1LC_0RG1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RD_0RG1RC_0LG1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_06 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD0RG_0RF0LE_1LB1LD_---0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD0LG_0LF0RE_1RB1RD_---0RE_0RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_07 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD1LD_1RF1LE_1LD0LC_---1RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD1RD_1LF1RE_1RD0RC_---1LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1578_08 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LD1RG_1RE0LD_1LF1LB_0RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RD1LG_1LE0RD_1RF1RB_0LA0RF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_09 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LG_0LE0RD_0RA1RF_1LC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD0RG_0RE0LD_0LA1LF_1RC---_1LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_0RD0RA_1LE0LF_0LE0LA_0RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_0LD0LA_1RE0RF_0RE0RA_0LG0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LC0LD_1LE0LD_1RF1LB_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RC0RD_1RE0RD_1LF1RB_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD---_1LE1RA_1RG0LF_1RE0LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD---_1RE1LA_1LG0RF_1LE0RE_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LD_1LE0LD_1RF1LB_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RD_1RE0RD_1LF1RB_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RG_0LF0LE_1LA0LC_1RA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0LG_0RF0RE_1RA0RC_1LA0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_15 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LA_1LE0LD_1RF1LB_1RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RA_1RE0RD_1LF1RB_1LG1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1578_16 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_0LE0LC_1RA0LD_1RG---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RE_0RE0RC_1LA0RD_1LG---_1LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_17 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD---_1LE0LB_1RA0LF_1LD1LF_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD---_1RE0RB_1LA0RF_1RD1RF_0LE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1578_18 : ~halts (TM_from_str "1RB1RD_1RC0RG_0RD---_1LE0LB_1RA0LF_1LD1LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0LD---_1RE0RB_1LA0RF_1RD1RF_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_19 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LC_---1RE_1RF0RA_1LC1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RC_---1LE_1LF0LA_1RC1RF_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_20 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LC_1LC1LE_1RG1LF_---0LD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RC_1RC1RE_1LG1RF_---0RD_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_21 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LD_0RG1LE_---0LF_0LG1LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RD_0LG1RE_---0RF_0RG1RC_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_22 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1LE0LD_1RF0LF_1RA1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD---_1RE0RD_1LF0RF_1LA1RG_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_23 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_0RA1RE_1RD1LF_0LF0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_0LA1LE_1LD1RF_0RF0RC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1578_24 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RE_0RF1LE_1LC0LE_---1RB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LE_0LF1RE_1RC0RE_---1LB_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
