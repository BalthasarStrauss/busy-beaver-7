(* CTL7D_1318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LE1RD_1LB0RF_1RG1LE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_0RE1LD_1RB0LF_1LG1RE_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RD_0LE1LD_1RF0LF_0RB0LG_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LD_0RE1RD_1LF0RF_0LB0RG_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0RD_1RF0LE_1LD0LB_0RG1RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0LD_1LF0RE_1RD0RB_0LG1LG_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_03 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1RA_1LE0LF_0RB1LF_0LG0RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD1LA_1RE0RF_0LB1RF_0RG0LE_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_04 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0LG_1RE0RD_1RF1RA_1LC0RD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0RG_1LE0LD_1LF1LA_1RC0LD_1RB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_0LF1LC_0RG0LC_0RE0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_0RF1RC_0LG0RC_0LE0RG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RF1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LF1LG_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_1RE1LD_1LB0LF_1LE1LB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_1LE1RD_1RB0RF_1RE1RB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_09 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RG_1LD1RE_1RF0LB_1RC1RF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LG_1RD1LE_1LF0RB_1LC1LF_0LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_10 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_1RE0LD_1LB1RA_1RG1LB_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_1LE0RD_1RB1LA_1LG1RB_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_11 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0LB_1LB0RG_0LE1LF_0LA0LF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0RB_1RB0LG_0RE1RF_0RA0RF_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LG_1RE1RC_1RF0LC_1LB1LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RG_1LE1LC_1LF0RC_1RB1RG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE1LA_1RF0RA_1LB0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1LE1RA_1LF0LA_1RB0RG_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RG_1LF0LF_0LB0LE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_1RE0LG_1RF0RF_0RB0RE_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_15 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1LE0RA_0LF0LD_1RG0LD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1RE0LA_0RF0RD_1LG0RD_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RD_1RF0LE_1LB0LB_1RC0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LD_1LF0RE_1RB0RB_1LC0LG_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_17 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1RF_1RB0LE_1LD0RF_1LC0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1LF_1LB0RE_1RD0LF_1RC0LG_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1318_18 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RB_1LE0LE_1RG0LF_1LE0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LB_1RE0RE_1LG0RF_1RE0RD_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_19 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RG_1RF1LE_0LD0LE_1RB0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0LG_1LF1RE_0RD0RE_1LB0RE_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_20 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RB_1LA0RE_1LF1RC_1LG1LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD1LB_1RA0LE_1RF1LC_1RG1RC_1RD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_21 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_22 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RG1RA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LG1LA_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1318_23 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RG1RD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LG1LD_1LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1318_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0LF0LE_0LC1LE_0RG0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0RF0RE_0RC1RE_0LG0RD_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
