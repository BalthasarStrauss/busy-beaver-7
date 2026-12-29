(* CTL7D_6420.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6420) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_0RG0LE_1LF1LA_1RB1LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_0LG0RE_1RF1RA_1LB1RB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_01 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0LD_1LE0RG_1LC0RB_1LB0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0RD_1RE0LG_1RC0LB_1RB0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_02 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE1RG_1LC0LA_0RB1RF_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE1LG_1RC0RA_0LB1LF_1RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LD0LE_0LF0LA_0LF1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LG_1RD0RE_0RF0RA_0RF1LG_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LA_1LE0RC_1LG0LF_1LG0RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RA_1RE0LC_1RG0RF_1RG0LA_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_05 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1LD_1LB1LG_0RB1RF_1LD0LB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1RD_1RB1RG_0LB1LF_1RD0RB_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_06 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0RA_1LD0LE_1LB0LB_1RG1RE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD0LA_1RD0RE_1RB0RB_1LG1LE_1LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_07 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RE_1RE1LF_1RC1RE_1RA0LF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LE_1LE1RF_1LC1LE_1LA0RF_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_08 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_0LE0RC_1LF0LB_0RD1RG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_0RE0LC_1RF0RB_0LD1LG_0RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_09 : ~halts (TM_from_str "1RB---_1LC0LA_1RG0LD_0LE0RD_1LF0LB_0RG0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LG0RD_0RE0LD_1RF0RB_0LG0RB_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LA_1LE0RD_1LF0RB_0LE0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RA_1RE0LD_1RF0LB_0RE0RC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_11 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_1LE1RB_1LB0LF_1LG0LE_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LA_1RE1LB_1RB0RF_1RG0RE_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_12 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RA_0LC1RE_1LF0RB_0LE1LD_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD1LA_0RC1LE_1RF0LB_0RE1RD_0LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_0RE0LE_1RA0LF_1RG0LD_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_0LE0RE_1LA0RF_1LG0RD_0LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_0RE1RD_0RB0LF_1LA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_0LE1LD_0LB0RF_1RA0LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_15 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LF1LD_1RE0LA_1LD0RC_0RG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RF1RD_1LE0RA_1RD0LC_0LG---_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6420_16 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RA_0LE0LD_1LA1RF_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LA_0RE0RD_1RA1LF_0LA1LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_17 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1LC_0RE0LD_1RA0RF_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD1RC_0LE0RD_1LA0LF_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_18 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LD_1RE0LF_0LC1LG_1LA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RD_1LE0RF_0RC1RG_1RA1RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_19 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LF_1RE0LG_0LC---_0RB0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RF_1LE0RG_0RC---_0LB0RG_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_20 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_0RE1LC_0RG1RF_1RE0LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LG_0LE1RC_0LG1LF_1LE0RC_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE0RA_0RF1RG_0LD0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE0LA_0LF1LG_0RD0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_22 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1LA_0LE1LE_1LF0LE_1LB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1RA_0RE1RE_1RF0RE_1RB0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_23 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LC_0LB0RE_1RF---_1RA0RG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6420_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
