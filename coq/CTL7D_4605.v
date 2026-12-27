(* CTL7D_4605.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4605) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4605_00 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_1LB0LB_0RF1RG_0RA1RE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE1RD_1RB0RB_0LF1LG_0LA1LE_0LC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_01 : ~halts (TM_from_str "1RB---_0LC1LG_1RA1LD_1RE0LG_1RF0RD_1LG0RC_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LA1RD_1LE0RG_1LF0LD_1RG0LC_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_02 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RB_1RE1LE_1LF0LC_0LA0LD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LB_1LE1RE_1RF0RC_0RA0RD_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_03 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LA_1RG1RC_0LE1LF_1LD0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RE1RA_1LG1LC_0RE1RF_1RD0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_04 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1RF1RE_1RD0RC_1RG1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_1LF1LE_1LD0LC_1LG1RF_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RE1LD_0LC1LF_0RB0RG_1LB0RC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LE1RD_0RC1RF_0LB0LG_1RB0LC_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_1LE0RD_1LC0LF_1RF1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_1RE0LD_1RC0RF_1LF1LG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_07 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0RF_1LE0RC_0RC0LF_1LB1LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD0LF_1RE0LC_0LC0RF_1RB1RG_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RG_1RE0LD_1LF0RC_1LD0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LG_1LE0RD_1RF0LC_1RD0RF_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_09 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RC_1LA0LC_1RF1RE_0RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LC_1RA0RC_1LF1LE_0LG0LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_---0LD_1LA1LB_1RF0LG_0RE1RB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_---0RD_1RA1RB_1LF0RG_0LE1LB_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_11 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_12 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_13 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD---_1LE0RG_1LA0LD_1LD1RF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD---_1RE0LG_1RA0RD_1RD1LF_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RF1LD_0LE1LC_1RF0RA_1RG0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LF1RD_0RE1RC_1LF0LA_1LG0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_15 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RE0RD_1LE1RD_1LA1LF_1RG0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LE0LD_1RE1LD_1RA1RF_1LG0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4605_16 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG0LF_0RG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG0RF_0LG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4605_17 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_0RG1LF_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_0LG1RF_1RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4605_18 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RC0LF_1RA---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LC0RF_1LA---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_1LE0RF_1RB1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_1RE0LF_1LB1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_20 : ~halts (TM_from_str "1RB0LD_1LC1LB_1LF1RA_1RA1RE_1RC1RG_0RD0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1RF1LA_1LA1LE_1LC1LG_0LD0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_21 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LB1LD_1LE1RA_1RA---_1LG1RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RB1RD_1RE1LA_1LA---_1RG1LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4605_22 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RD_1RE1RC_1LF1RG_1LG0LF_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LD_1LE1LC_1RF1LG_1RG0RF_0LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_0LG0LE_1LC1RA_---0LB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LG_0RG0RE_1RC1LA_---0RB_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4605_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF0LA_0RG1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF0RA_0LG1RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
