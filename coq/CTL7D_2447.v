(* CTL7D_2447.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2447) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LD0LD_1RE1LB_0RA1RF_---0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RD0RD_1LE1RB_0LA1LF_---0LG_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA0LD_1LE0LG_0RA---_0RA0RG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA0RD_1RE0RG_0LA---_0LA0LG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RA0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LA0LD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RB0LD_1RE1LA_1RC1RF_0RG---_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LB0RD_1LE1RA_1LC1LF_0LG---_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD1RD_---0LE_1LA0LF_1RG1LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RD1LD_---0RE_1RA0RF_1LG1RE_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_06 : ~halts (TM_from_str "1RB1LC_1RC0LC_1RD0LB_1RE0RF_1LA0RC_1RG1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1LD0RB_1LE0LF_1RA0LC_1LG1LB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_07 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0RB_0RF1LE_1LG1LD_---0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_0RD0LB_0LF1RE_1RG1RD_---0RE_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RD1LC_1RE0LA_1RB1RD_0RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1LD1RC_1LE0RA_1LB1LD_0LG---_0LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_09 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RB1LD_1LA0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LB1RD_1RA0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_10 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF0RD_1LA0LF_0RC0RF_0RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF0LD_1RA0RF_0LC0LF_0LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_11 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_1LE0LA_1RB0LG_0RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_1RE0RA_1LB0RG_0LC0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_1RA0LD_1RG0RE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_1LA0RD_1LG0LE_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2447_13 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD1RF_1RE1RB_1LA0RD_0RG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD1LF_1LE1LB_1RA0LD_0LG---_1LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2447_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD---_1LA0LG_0RA1RF_0RD1LD_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD---_1RA0RG_0LA1LF_0LD1RD_0RF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_15 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RB_0LA1LE_1LF0LF_1RG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LB_0RA1RE_1RF0RF_1LG0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_16 : ~halts (TM_from_str "1RB1LD_1LC---_1LF0RA_1RE0LF_1RC0RD_1LD0LG_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RF0LA_1LE0RF_1LC0LD_1RD0RG_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_17 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LD1RD_1LA0LA_0RC1RF_1LF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0RD1LD_1RA0RA_0LC1LF_1RF0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_18 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF0LD_1LE1LG_1LA0LB_1RB0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LF0RD_1RE1RG_1RA0RB_1LB0LC_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_19 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_1LA1LG_---0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_1RA1RG_---0LG_1LA0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_20 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LC1RD_1LA1LE_0RA0LF_1RG---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RC1LD_1RA1RE_0LA0RF_1LG---_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LE0RA_0LC0LB_1RF1LD_1RC0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RE0LA_0RC0RB_1LF1RD_1LC0LF_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2447_22 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RA0LC_0RE0RF_---1RD_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LA0RC_0LE0LF_---1LD_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2447_23 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_1LA1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_1RA1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2447_24 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RE0LD_1LC1LE_1LA0RF_1RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LE0RD_1RC1RE_1RA0LF_1LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
