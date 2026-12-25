(* CTL7D_476.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 476) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RE0LD_1LB0RA_1RF1LD_0RG1RC_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LE0RD_1RB0LA_1LF1RD_0LG1LC_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LD0RB_1RE0RB_0RF0RD_1LG1LB_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RD0LB_1LE0LB_0LF0LD_1RG1RB_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_02 : ~halts (TM_from_str "1RB---_0LC0RD_0RF1RD_0RE0LB_0RF0RB_1LF1LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LF1LD_0LE0RB_0LF0LB_1RF1RG_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RF1LD_1RB0LG_0RC1LA_0LD1LF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LF1RD_1LB0RG_0LC1RA_0RD1RF_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_04 : ~halts (TM_from_str "1RB---_0LC1LD_0LE0RD_1LB0RF_1RE0LD_1RG0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_0RE0LD_1RB0LF_1LE0RD_1LG0RE_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1RB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_06 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LC0LC_1RF0RC_1LG0RA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_1RC0RC_1LF0LC_1RG0LA_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_07 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1RA1LC_1RF1LE_0RD1RC_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_1LA1RC_1LF1RE_0LD1LC_0LB1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_476_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RF_0LE1RC_1LG0RB_1RE1RA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LF_0RE1LC_1RG0LB_1LE1LA_1RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_476_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LE0RB_1LF0LD_0LG1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0LG_1RE0LB_1RF0RD_0RG1RA_1LB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_10 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_0LE0LG_0RF1RF_1LD0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_0RE0RG_0LF1LF_1RD0LB_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_476_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE0LD_1LB0RA_0LB0LG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LA_1LE0RD_1RB0LA_0RB0RG_0RD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_13 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_0LG0LF_1LC1LE_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_0RG0RF_1RC1RE_0LF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_14 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RE_1RC0LG_1RF0RD_0RD1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD1LE_1LC0RG_1LF0LD_0LD1LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_15 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_0LE0RB_1LC1LE_1LD0LA_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RF_0RE0LB_1RC1RE_1RD0RA_0RA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_16 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0LC_1RE0LB_1RG1RC_1LE1RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0RC_1LE0RB_1LG1LC_1RE1LE_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_17 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_0RE1RA_1RF1LG_1LC0LC_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RF_0LE1LA_1LF1RG_1RC0RC_1RE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_18 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_0RE1LE_1RF1RB_1LD0LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_0LE1RE_1LF1LB_1RD0RF_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_19 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0RE1RG_0LF1RE_1LB1RA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0LE1LG_0RF1LE_1RB1LA_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_476_20 : ~halts (TM_from_str "1RB---_1LC0LC_1LE1LD_1LC0LG_1LF1LA_1RG1RD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RE1RD_1RC0RG_1RF1RA_1LG1LD_1RE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_21 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE1LE_1LB1RF_0RG0RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE1RE_1RB1LF_0LG0LC_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_476_22 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_1RE1LB_1RG0RF_1LC1RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LF1RD_1LE1RB_1LG0LF_1RC1LE_1LA1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_23 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0LC_0RE0LB_1RE0RF_1RG1RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RD0RC_0LE0RB_1LE0LF_1LG1LA_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_476_24 : ~halts (TM_from_str "1RB---_1LC0LE_1LF1LD_1LE1LC_1RF1LB_0RG0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RF1RD_1RE1RC_1LF1RB_0LG0RD_1LA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
