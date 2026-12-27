(* CTL7D_2906.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2906) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RA_---0LE_1LG1LF_0RB0LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD1LA_---0RE_1RG1RF_0LB0RD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RF_0LE1LA_0RB1LC_1RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LF_0RE1RA_0LB1RC_1LG1LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LA_0LC0LE_1RF0RA_1LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1RA_0RC0RE_1LF0LA_1RC1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RE_1LA0LA_0RF1RB_---1RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LE_1RA0RA_0LF1LB_---1LG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RE0LE_1RA0LD_1RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LE0RE_1LA0RD_1LG1LE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RG_1LA1LE_0LF0RF_---0LC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LG_1RA1RE_0RF0LF_---0RC_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1RE0LF_1LA0RA_0LB0LD_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1LE0RF_1RA0LA_0RB0RD_0RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1RE0LF_1LA0RG_0LB0LD_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1LE0RF_1RA0LG_0RB0RD_0RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_08 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LA_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RA_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LB0LG_---1RA_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RB0RG_---1LA_0LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2906_10 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1RE_---1LE_1LG0LF_1LA1RC_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD1LE_---1RE_1RG0RF_1RA1LC_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LD0RC_1LE0LA_1LA1LF_0LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RD0LC_1RE0RA_1RA1RF_0RG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RG_1LA0LB_1LA1RF_1RE0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LG_1RA0RB_1RA1LF_1LE0LB_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LG0RD_1RE1RC_1LA0LA_1RG0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_0RG0LD_1LE1LC_1RA0RA_1LG0LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_15 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1LF_0LA0RG_1LB0LC_1RG---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1RF_0RA0LG_1RB0RC_1LG---_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2906_16 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0RE---_1LF0LA_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0LE---_1RF0RA_0RA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2906_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0RE---_1LF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0LE---_1RF0RA_1LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2906_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD---_0LE1RG_1RG1LF_1LA0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_0RD---_0RE1LG_1LG1RF_1RA0RD_1LF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_19 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA---_0LA0RF_0LG1RG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA---_0RA0LF_0RG1LG_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_20 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA0RE_0LA0RF_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA0LE_0RA0LF_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD---_1LA0LA_1LF0LD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD---_1RA0RA_1RF0RD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA---_1LA0LF_1LG1LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LA_0RA---_1RA0RF_1RG1RD_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2906_23 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0LC_1LE---_1LF0RC_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD0RC_1RE---_1RF0LC_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2906_24 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD1RC_---0RA_1RF1LF_0LG0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1LD1LC_---0LA_1LF1RF_0RG0RE_1LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
