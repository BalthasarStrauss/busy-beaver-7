(* CTL7D_2345.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2345) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RB1LD_1LC0LG_0RA0LF_0RF0RD_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB1RD_1RC0RG_0LA0RF_0LF0LD_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LC_1LF0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RC_1RF0LG_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_1RE0LC_0LE1RA_0RG0LB_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_1LE0RC_0RE1LA_0LG0RB_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB0RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB0LG_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_04 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LF_1LC1RE_1LF0RG_0LB1LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD1RF_1RC1LE_1RF0LG_0RB1RD_0LA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LD_0RF1LC_1RF1RD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LG_0RE0RD_0LF1RC_1LF1LD_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_06 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0LF_1RE0RE_1LF1RG_0LD0LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0RF_1LE0LE_1RF1LG_0RD0RB_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2345_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_1RF1LE_1LD0LB_0RB1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_1LF1RE_1RD0RB_0LB1RE_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_08 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1RC1LB_0LF0LB_1RA1RC_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1LC1RB_0RF0RB_1LA1LC_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LC_1RE0LG_1RF0RE_1LD1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RC_1LE0RG_1LF0LE_1RD1LA_1RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_11 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LB_0RE0RA_1LF1LG_0LC1LC_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RB_0LE0LA_1RF1RG_0RC1RC_0RF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_12 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_0LE1LD_0RG1LC_0RC1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_0RE1RD_0LG1RC_0LC1LF_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_13 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RA_1LE0LG_0LF0LD_1LB0LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LA_1RE0RG_0RF0RD_1RB0RE_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE0LE_1LC1RB_0LA1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE0RE_1RC1LB_0RA1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_15 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0LB_1LE0LE_1RF0LD_1RG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD0RB_1RE0RE_1LF0RD_1LG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_16 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RB_1RE1LB_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LB_1LE1RB_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_17 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RA_1RG0LE_1LD0LF_1RF1LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LA_1LG0RE_1RD0RF_1LF1RE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2345_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LE0LD_0LF1LE_1RA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LE_1RE0RD_0RF1RE_1LA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RC1LE_1RD0LF_1RA0LE_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LC1RE_1LD0RF_1LA0RE_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_22 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_23 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1LA1LD_0LF0RB_1RG0LB_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1RA1RD_0RF0LB_1LG0RB_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2345_24 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RG_1LE1RB_1LF0LE_0LA1LD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LG_1RE1LB_1RF0RE_0RA1RD_1LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
