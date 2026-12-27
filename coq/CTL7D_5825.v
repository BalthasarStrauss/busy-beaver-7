(* CTL7D_5825.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5825) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_00 : ~halts (TM_from_str "1RB---_1LC0LD_0LB1LA_1LG0RE_1RF1RE_1LB0RF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RB1RA_1RG0LE_1LF1LE_1RB0LF_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LB1LD_1LE1RG_0LF0LA_1RF1RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RB1RD_1RE1LG_0RF0RA_1LF1LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_02 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LB0LA_0RA0RE_1RB0RG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE0RD_0RB0RA_0LA0LE_1LB0LG_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RG0LD_0RD1RE_1LB0RG_0LA0LC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LG0RD_0LD1LE_1RB0LG_0RA0RC_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_04 : ~halts (TM_from_str "1RB---_1LC1LG_0LF0RD_0RG1LE_0LF0LC_0LD0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RF0LD_0LG1RE_0RF0RC_0RD0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_05 : ~halts (TM_from_str "1RB---_1LC1LG_0RE1LD_1LB0LF_0RD1RE_0RB0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LE1RD_1RB0RF_0LD1LE_0LB0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_0LE0LC_0RF0LG_1RF0RB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF1RD_0RE0RC_0LF0RG_1LF0LB_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5825_07 : ~halts (TM_from_str "1RB---_1LC1RB_1RC1RD_1RF1LE_1LC0LE_0RG1RB_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LC1LD_1LF1RE_1RC0RE_0LG1LB_0LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LA_1LE0RD_1LF0RB_0LE1LB_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RA_1RE0LD_1RF0LB_0RE1RB_1LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LG0LD_1LA0LE_0LD1RF_1RC0RF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RG0RD_1RA0RE_0RD1LF_1LC0LF_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LE0LC_1RF1LB_1RB0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_0RE0RC_1LF1RB_1LB0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_11 : ~halts (TM_from_str "1RB---_1LC1RF_1LG1LD_0RE0RB_0LB1LA_1LC0RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG1RD_0LE0LB_0RB1RA_1RC0LG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_12 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RB_0RB1LE_0LA0LF_0LG1LF_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD1LB_0LB1RE_0RA0RF_0RG1RF_1LD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5825_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RF_0LE1RE_0RA1LB_0LA0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LF_0RE1LE_0LA1RB_0RA0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RC_1RF1LE_0RF0LD_1LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LC_1LF1RE_0LF0RD_1RG0LA_1RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_15 : ~halts (TM_from_str "1RB---_1RC0RD_1LC0RB_0RE0RG_1LF---_0LF1RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RC0LB_0LE0LG_1RF---_0RF1LA_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_0LD0LC_0RF0RB_1RG0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_0RD0RC_0LF0LB_1LG0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1RD0LE_0RB1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_1LD0RE_0LB1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_18 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LC_0RF0LE_1RG1RF_0RE0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD0RC_0LF0RE_1LG1LF_0LE0LA_1RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_19 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_1LF0RE_1RG1RD_0RB0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_1RF0LE_1LG1LD_0LB0RC_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_20 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RF_1LE---_0LE0RA_0RD0LG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LF_1RE---_0RE0LA_0LD0RG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_21 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LB1RD_0RE1RC_1LA1RB_0LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RB1LD_0LE1LC_1RA1LB_0RG0RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD0RA_1RE1LE_1LB0LE_---1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD0LA_1LE1RE_1RB0RE_---1LG_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5825_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF0LD_1LA0RE_1RC---_1LA1LG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF0RD_1RA0LE_1LC---_1RA1RG_1LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5825_24 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LC1RD_1LA0RE_0RB1RA_1RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RC1LD_1RA0LE_0LB1LA_1LB1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
