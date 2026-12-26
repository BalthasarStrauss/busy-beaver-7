(* CTL7D_2065.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2065) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0RD_0LE1LD_1RF0LF_1RG0LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---0LD_0RE1RD_1LF0RF_1LG0RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_0RA1RB_0RF1RE_1RG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_0LA1LB_0LF1LE_1LG1RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_02 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF0LE_1RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF0RE_1LA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA0LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RA_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LA_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_05 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RD1LE_1RA0LF_1LG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LD1RE_1LA0RF_1RG1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_06 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_1LE1RD_1RF0LE_0RA0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_1RE1LD_1LF0RE_0LA0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_07 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD1LB_1LD1RA_1RF1RD_0LD---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD1RB_1RD1LA_1LF1LD_0RD---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LC0LC_0RF1RB_---0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RC0RC_0LF1LB_---0LG_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_09 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_1RE1RB_1RA1RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_1LE1LB_1LA1LD_1RG---_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_1RC1LD_0RG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0RE_1LC1RD_0LG---_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0RD_---1RC_0RF0LE_0LB1LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE0LD_---1LC_0LF0RE_0RB1RG_1LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_12 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_0LA0LC_1LC1RF_1RB0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_0RA0RC_1RC1LF_1LB0LG_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_13 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RE_1LA0RC_0LA1LF_0LG0LD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LE_1RA0LC_0RA1RF_0RG0RD_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_14 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RG_0RE1RC_0LF1RA_1LD1LF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LG_0LE1LC_0RF1LA_1RD1RF_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_15 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD---_1LG0LA_1RF0LF_1RD1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD---_1RG0RA_1LF0RF_1LD1RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_16 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RG_1LE0LE_1RF0LD_0LE0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LG_1RE0RE_1LF0RD_0RE0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2065_17 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD1LE_1LC0RB_1RG1LF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1LD1RE_1RC0LB_1LG1RF_0LC0RC_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2065_18 : ~halts (TM_from_str "1RB0RE_1RC1LD_1RD1LE_1LC1LC_1RG1LF_1RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1LD1RE_1RC1RC_1LG1RF_1LG0RC_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_19 : ~halts (TM_from_str "1RB0RF_0LC---_---0RD_1LE0LA_0LF1LE_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_---0LD_1RE0RA_0RF1RE_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_20 : ~halts (TM_from_str "1RB0RF_0LC0LF_---1LD_1RE1LD_1RG1LB_1RE0LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_---1RD_1LE1RD_1LG1RB_1LE0RE_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_21 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LG0RD_1RE---_1LB1RA_0RC0LE_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_0RG0LD_1LE---_1RB1LA_0LC0RE_1RF0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2065_22 : ~halts (TM_from_str "1RB0RF_0LC0RC_1LD1LC_0LE0LB_0RF1RA_1RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1RD1RC_0RE0RB_0LF1LA_1LG---_0RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2065_23 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LA1RD_1RE---_1LF0RC_1RA0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_1RA1LD_1LE---_1RF0LC_1LA0RG_1RF0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2065_24 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA1RC_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA1LC_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
