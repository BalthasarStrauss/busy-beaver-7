(* CTL7D_1621.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1621) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_00 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RA_1LE0LG_0RB0LF_1RE0LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1LA_1RE0RG_0LB0RF_1LE0RD_0RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0LD_1RB0LC_0RG1RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0RD_1LB0RC_0LG1LA_1LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_02 : ~halts (TM_from_str "1RB---_0RC1RB_1RD1RE_1LC1RG_1RA1LF_0LE0LF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD1LE_1RC1LG_1LA1RF_0RE0RF_1RD0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_03 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RE_1LB0RA_1LF1RB_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LE_1RB0LA_1RF1LB_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_04 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LE1RA_0LF0LE_1LC0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RE1LA_0RF0RE_1RC0LG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1621_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RG_0LE0RE_0LF0LC_0RA1LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LG_0RE0LE_0RF0RC_0LA1RE_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_06 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_0RE0LC_1RF1LE_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_0LE0RC_1LF1RE_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_07 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1LG_1LE1LA_1RF1RG_1LD0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD1RG_1RE1RA_1LF1LG_1RD0LE_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_08 : ~halts (TM_from_str "1RB---_1LB1RC_1RG0RD_1RE0LF_0RB1RA_1LD0LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LG0LD_1LE0RF_0LB1LA_1RD0RD_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1621_09 : ~halts (TM_from_str "1RB---_1LC0LB_0RD1RC_1LE1RE_1RF0RC_1RG1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LD1LC_1RE1LE_1LF0LC_1LG1RF_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_10 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RD0RE_1RF0RA_1RG1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LD0LE_1LF0LA_1LG1LE_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1621_11 : ~halts (TM_from_str "1RB---_1LC0LD_0RE0LD_0LB0RD_1LF0RF_0LG1RA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LE0RD_0RB0LD_1RF0LF_0RG1LA_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_12 : ~halts (TM_from_str "1RB---_1LC0LE_0LD1LB_1RA1LG_1LB0RF_1RD1RB_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD1RB_1LA1RG_1RB0LF_1LD1LB_0LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_13 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1RD_1LE1LD_1RF0LB_0LA0RG_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RA1LD_1RE1RD_1LF0RB_0RA0LG_0LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_14 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_1LE0RF_1RB0LF_0RG0LE_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_1RE0LF_1LB0RF_0LG0RE_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LE1LD_1RB0LF_1RD0LE_1LG1LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RE1RD_1LB0RF_1LD0RE_1RG1RD_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_16 : ~halts (TM_from_str "1RB---_1LC0RC_0LG1LD_1RE0LC_1LA1RF_0RF1RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RG1RD_1LE0RC_1RA1LF_0LF1LB_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_17 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LB_1LE0LC_1RE0RF_1RA1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD1RB_1RE0RC_1LE0LF_1LA1LG_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_18 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1LB_1RB1LE_0LF0RG_1RD0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LD1RB_1LB1RE_0RF0LG_1LD0RB_0LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_19 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RF_0RD0RD_1LG0LF_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LF_0LD0LD_1RG0RF_0RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_20 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_0LE0LB_1LF1RA_1RG0RD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_0RE0RB_1RF1LA_1LG0LD_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_21 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE1LD_1RB0LC_0RA1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE1RD_1LB0RC_0LA1LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_22 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0LE0LA_0RA1RB_1LB0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0RE0RA_0LA1LB_1RB0LG_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_23 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_0LE1RA_1RG1RD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_0RE1LA_1LG1LD_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1621_24 : ~halts (TM_from_str "1RB---_1LC1LB_1RG1RD_1RA1RE_1LF0RB_1RC0LF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LG1LD_1LA1LE_1RF0LB_1LC0RF_0RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
