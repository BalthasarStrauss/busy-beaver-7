(* CTL7D_2204.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2204) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD---_1LE1LD_0LF1LF_0RA0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD---_1RE1RD_0RF1RF_0LA0RD_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LC_0RE0RG_1LF1RA_0LF1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD0RC_0LE0LG_1RF1LA_0RF1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LD_0LE1LC_0RF1LD_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD0RD_0RE1RC_0LF1RD_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2204_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LB_1LE0LD_1LB1LD_1RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RB_1RE0RD_1RB1RD_1LA1LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2204_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LB_1LE0LD_1RB1LD_1RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RB_1RE0RD_1LB1RD_1LA1LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LE_0LC---_1RA1LF_1LE0LC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1RE_0RC---_1LA1RF_1RE0RC_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1RE_0LE1LD_1RA1LF_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1LE_0RE1RD_1LA1RF_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1RE_0LE1LD_1RA1LF_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD1LE_0RE1RD_1LA1RF_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LC1LD_1RG0LE_1LF1LB_0LD0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_0RC1RD_1LG0RE_1RF1RB_0RD0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_09 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD1LG_0RE1LD_---1LF_1RA0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_0RD1RG_0LE1RD_---1RF_1LA0RC_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_10 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD1RA_1LE0LF_0LF0LD_0RB1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD1LA_1RE0RF_0RF0RD_0LB1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_11 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0LE_1RF1LC_1LC0LD_---1RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0RE_1LF1RC_1RC0RD_---1LA_0LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1RA_---1LE_1LB0LF_1LE0LD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1LA_---1RE_1RB0RF_1RE0RD_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_13 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0LE_0LE0LC_0LF1LD_1LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0RE_0RE0RC_0RF1RD_1RG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_14 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0LE_0LE0LC_0LF1LD_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0RE_0RE0RC_0RF1RD_1RG1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_15 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD1LA_1LD0LE_1RB1LF_---0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD1RA_1RD0RE_1LB1RF_---0RC_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_16 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD1RB_1LE0RD_0LC0LF_0LE0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD1LB_1RE0LD_0RC0RF_0RE0RA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_17 : ~halts (TM_from_str "1RB1RG_1RC1LA_0RD0LF_1RE0RA_1LF1RC_0LC0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_0LD0RF_1LE0LA_1RF1LC_0RC0RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_18 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD0RE_1LE0LD_0LF0RF_1RA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD0LE_1RE0RD_0RF0LF_1LA1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_19 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD0RE_1LF0LC_1RD0RA_0RB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD0LE_1RF0RC_1LD0LA_0LB0RD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_20 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD0RF_1RF1LE_1RB0LE_0RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD0LF_1LF1RE_1LB0RE_0LA1LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_21 : ~halts (TM_from_str "1RB1RG_1RC1LA_1RD1RE_0LE1LD_1RA1LF_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1LD1LE_0RE1RD_1LA1RF_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_22 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RF_1RA1LE_0LD0LD_1LD0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD0LF_1LA1RE_0RD0RD_1RD0LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2204_23 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD1LE_---1LC_1RF0LE_1RA0LB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD1RE_---1RC_1LF0RE_1LA0RB_1LD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2204_24 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RB_0LF1LE_1LA0LF_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LB_0RF1RE_1RA0RF_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
