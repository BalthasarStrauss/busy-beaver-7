(* CTL7D_3238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD---_1LE0LE_0LF0RG_1LA0RA_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD---_1RE0RE_0RF0LG_1RA0LA_0LF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_01 : ~halts (TM_from_str "1RB1LC_1LC0LB_0RE1LD_1LB1LA_1RF1RE_0RA1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_0LE1RD_1RB1RA_1LF1LE_0LA1LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_02 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_1RF0RE_1RD1RG_1LA---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_1LF0LE_1LD1LG_1RA---_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LA1LD_1RE---_0LC1LE_1RG1RB_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RA1RD_1LE---_0RC1RE_1LG1LB_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_04 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_05 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1LF_1RE0LD_0LC---_1RB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1RF_1LE0RD_0RC---_1LB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_06 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1RF_1RG0LE_---1LB_0LG0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1LF_1LG0RE_---1RB_0RG0RF_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_07 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RB_1LE0RA_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0LB_1RE0LA_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RA_1LF0LC_1LC1LG_1RB1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LA_1RF0RC_1RC1RG_1LB1RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_09 : ~halts (TM_from_str "1RB1LD_0LB1LC_1LA1RC_1RE0LA_0RC0RF_0LD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1RA1LC_1LE0RA_0LC0LF_0RD1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_10 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LA1LC_1RB1LE_1RF0LF_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_1RA1RC_1LB1RE_1LF0RF_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD1LC_1RE0LA_0LA0RA_1RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RD1RC_1LE0RA_0RA0LA_1LG0LD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3238_12 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LF0RD_1LA0LG_0RB1RC_---0LA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RF0LD_1RA0RG_0LB1LC_---0RA_1RE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LG0LD_1RE---_1LF0RB_1RG0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RG0RD_1LE---_1RF0LB_1LG0RE_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_14 : ~halts (TM_from_str "1RB1LD_0LC1RF_0RD1RC_1LE0LG_1LA0LE_1RF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_0LD1LC_1RE0RG_1RA0RE_1LF0LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_15 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE1LF_0LA0LD_1RG0RE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE1RF_0RA0RD_1LG0LE_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_16 : ~halts (TM_from_str "1RB1LD_0RC0RD_0LD0RG_1LE1LF_0LA1LF_0LB---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_0RD0LG_1RE1RF_0RA1RF_0RB---_1RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3238_17 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0LG_1LA1RE_1LG0LF_1RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD0RG_1RA1LE_1RG0RF_1LB1RA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3238_18 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD0RA_1LA0LF_1RG1RF_1LC0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD0LA_1RA0RF_1LG1LF_1RC0LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3238_19 : ~halts (TM_from_str "1RB1LD_1LC---_0RD1RC_0LE1RE_0RF0LA_1RG1RB_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0LD1LC_0RE1LE_0LF0RA_1LG1LB_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_20 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LC0LD_1LA1RF_0RG1RA_0RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0RC0RD_1RA1LF_0LG1LA_0LA0LE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_21 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LC_0LG0LE_1RA0LA_---0RC_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RC_0RG0RE_1LA0RA_---0LC_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3238_22 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE0RA_0RD0LE_1LF0RC_1LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE0LA_0LD0RE_1RF0LC_1RA1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_23 : ~halts (TM_from_str "1RB1LD_1LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3238_24 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RE1LD_1RE0LA_1RG1RB_1LD1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LE1RD_1LE0RA_1LG1LB_1RD1LE_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
