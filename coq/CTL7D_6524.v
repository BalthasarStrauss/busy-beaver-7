(* CTL7D_6524.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6524) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_00 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RA_0LE1LE_1LB1LF_0LD---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0LA_0RE1RE_1RB1RF_0RD---_0RE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_01 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD1RD_0LD0RE_1LF0RC_1LB---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD1LD_0RD0LE_1RF0LC_1RB---_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_1LF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_1RF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LE1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_04 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0RG_1LE0LD_0RF1RB_0LC1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0LG_1RE0RD_0LF1LB_0RC1LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0RB_1LE1RG_0LB0LD_1RD---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0LB_1RE1LG_0RB0RD_1LD---_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RF1RD_---0LE_1RC1LB_0RG1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LF1LD_---0RE_1LC1RB_0LG1LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LC_0RB0LC_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RC_0LB0RC_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0RD_1LE1RA_1LB0LB_1RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0LD_1RE1LA_1RB0RB_1LG1LB_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0RA_1RE0LA_1LF0LF_1RC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1LD0LA_1LE0RA_1RF0RF_1LC0RE_0LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_0LE0LE_1LF0LA_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_0RE0RE_1RF0RA_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LC1LD_1LF1RE_0RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_0RC1RD_1RF1LE_0LA0LB_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1RF0LE_1LG1LB_1RG---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LF_1LF0RE_1RG1RB_1LG---_0LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_14 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1RF0LE_1LD0LE_1LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB0RF_1LF0RE_1RD0RE_1RD0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_15 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RA1LC_0RE1RD_1RF1RG_0RB---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LA1RC_0LE1LD_1LF1LG_0LB---_1LB0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_16 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RE_1LB1LA_1RF0LA_1RG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LE_1RB1RA_1LF0RA_1LG---_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_17 : ~halts (TM_from_str "1RB1LC_1LB1RC_---0LD_1LG0RE_1LF0RD_1RA0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_---0RD_1RG0LE_1RF0LD_1LA0RA_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6524_18 : ~halts (TM_from_str "1RB1LC_1LC0LA_---0LD_1LE0RF_1RF0LE_1LG0RD_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_---0RD_1RE0LF_1LF0RE_1RG0LD_0LB0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_19 : ~halts (TM_from_str "1RB1LC_1LC1RC_0LD0RB_1RE0LC_1RF0RA_0RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LC_0RD0LB_1LE0RC_1LF0LA_0LB0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_20 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD0LC_1RB1RF_0RD---_1RA1LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD0RC_1LB1LF_0LD---_1LA1RG_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_21 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LE_1LE0LA_0LB0RF_0RG1LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RE_1RE0RA_0RB0LF_0LG1RD_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_22 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD0RE_1LE0RB_---1RF_1LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD0LE_1RE0LB_---1LF_1RG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_23 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0LE_0RG0LA_1LB0RF_1RB---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RB0RE_0LG0RA_1RB0LF_1LB---_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6524_24 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RC1RA_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LC1LA_---0RE_1RF0LG_1LG0RF_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
