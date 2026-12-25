(* CTL7D_353.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 353) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LB_1LB0LD_1RF0LG_0RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RB_1RB0RD_1LF0RG_0LA0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LC_1LA0LA_0LF0RG_0LC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RC_1RA0RA_0RF0LG_0RC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_02 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LC_1LA0LA_0LF0RG_0RB---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RC_1RA0RA_0RF0LG_0LB---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_03 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LC_1LA0LA_1LF0RG_0RG---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RC_1RA0RA_1RF0LG_0LG---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LC_1LA0LA_1LF0RG_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RC_1RA0RA_1RF0LG_1LC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_05 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LE_1RE0LD_0LF0RG_0RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RE_1LE0RD_0RF0LG_0LA0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_06 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RE_1LA0LA_0LF0RG_0LC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LE_1RA0RA_0RF0LG_0RC---_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_07 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RG_0RE1LD_---1LF_0LA1LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LG_0LE1RD_---1RF_0RA1RB_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_08 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RG_0RE1LD_---1LF_0LA1LB_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LG_0LE1RD_---1RF_0RA1RB_0LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_09 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD---_1LA0RG_1LA1LF_1RD1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD---_1RA0LG_1RA1RF_1LD1RE_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RA_1LA1RG_0LB1LF_0LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LA_1RA1LG_0RB1RF_0RA0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_11 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RG_0LA---_1LA1LF_1RC1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LG_0RA---_1RA1RF_1LC1RE_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_12 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD0RG_1LA0LF_1RA0LD_1LA0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD0LG_1RA0RF_1LA0RD_1RA0RA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD---_1LE1LG_1LA0LD_1RA0RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD---_1RE1RG_1RA0RD_1LA0LE_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0LB_1LD1RA_1LC0LA_1RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0RB_1RD1LA_1RC0RA_1LD0LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_353_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD0RG_1LE1LB_1LA0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD0LG_1RE1RB_1RA0RD_1LA0LE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RE_1LD0LA_1LA1RD_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LE_1RD0RA_1RA1LD_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LD1LA_1RD0LA_1RB1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RD1RA_1LD0RA_1LB1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LF1LA_1RD0LA_1RB1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1RF1RA_1LD0RA_1LB1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RG1LA_1LA0LA_1RB0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1LG1RA_1RA0RA_1LB0LG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1RA1LA_1LA0LA_1RB0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1LA1RA_1RA0RA_1LB0LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_353_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1RE1LD_---1RF_1LC0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1LE1RD_---1LF_1RC0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RB1LA_1RD0LA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LB1RA_1LD0RA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_23 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_1LA1LC_1RB---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LG0RA_1RA1RC_1LB---_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_353_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_1RA0LA_1RC1LE_1LC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_1LA0RA_1LC1RE_1RC0LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
