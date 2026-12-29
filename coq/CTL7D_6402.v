(* CTL7D_6402.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6402) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_00 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1RD_0LA1LF_1LD1LB_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1LD_0RA1RF_1RD1RB_0LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1RF0LE_1LF1LA_1RB1LB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1LF0RE_1RF1RA_1LB1RB_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0LE_1LE0LF_0RB0LF_1LG1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0RE_1RE0RF_0LB0RF_1RG1RA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LG1LA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RG1RA_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_05 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LE_1RE1LB_1LE0LF_0LA0LG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RE_1LE1RB_1RE0RF_0RA0RG_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_06 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE0LA_0LE1RC_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE0RA_0RE1LC_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_07 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1RG_1LE0RG_0LF1LE_1LA0RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD1LG_1RE0LG_0RF1RE_1RA0LB_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_08 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RC_1LB1RC_1LF0RC_0LG0LA_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LC_1RB1LC_1RF0LC_0RG0RA_0RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_09 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LF_1RA1LF_0RC0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0RF_1LA1RF_0LC0RG_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_10 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RB_0LE0RB_1LG1LF_1RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LB_0RE0LB_1RG1RF_1LG1LA_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LA_0RG0LC_0LB0LF_1RD0RA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1RA_0LG0RC_0RB0RF_1LD0LA_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RF1RE_0LB1RD_0RG0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LF1LE_0RB1LD_0LG0RG_0RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_1LE0LG_1LF0RA_0LC0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_1RE0RG_1RF0LA_0RC0RE_0LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB0LG_1RF0RA_1LG0LC_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE1RD_0RB0RG_1LF0LA_1RG0RC_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_15 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LD_1LE1RB_0LF0LC_0RF0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RD_1RE1LB_0RF0RC_0LF0LA_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_16 : ~halts (TM_from_str "1RB---_1LC1LF_0LC1RD_0RE0RD_0RB0LG_0LA0RE_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RC1LD_0LE0LD_0LB0RG_0RA0LE_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6402_17 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RB_1RF1LC_0LC1LE_1RA0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LB_1LF1RC_0RC1RE_1LA0LG_0LB0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_18 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_0LF0LE_1LB1LD_1RA0RC_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_0RF0RE_1RB1RD_1LA0LC_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6402_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RF_0RF0LE_0LD0LC_0RG0RA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LF_0LF0RE_0RD0RC_0LG0LA_1LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_20 : ~halts (TM_from_str "1RB0LA_0RC0RB_1RD1LA_1LE1LD_1LC1LF_1LG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1LD1RA_1RE1RD_1RC1RF_1RG---_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_21 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA0LF_0LG0RF_0LC---_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1RD1LA_0RA0RF_0RG0LF_0RC---_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_22 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD1LC_0RE0LD_1RF0RG_1RA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD1RC_0LE0RD_1LF0LG_1LA1LE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_23 : ~halts (TM_from_str "1RB0LC_0RC0LE_0LD0RA_1LB0LG_1LA1RF_0RA---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RE_0RD0LA_1RB0RG_1RA1LF_0LA---_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6402_24 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RC0LF_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LC0RF_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
