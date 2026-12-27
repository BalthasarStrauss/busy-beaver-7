(* CTL7D_2919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1RD_1LB0RE_0RD1RF_0LC0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF1LD_1RB0LE_0LD1LF_0RC0RG_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_01 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LB_0LE0RC_1RF1RE_0RA0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0RB_0RE0LC_1LF1LE_0LA0RG_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_02 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LD_1LC1RF_0LF0RD_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RD_1RC1LF_0RF0LD_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_0LD1LG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_0RD1RG_1LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LC0LF_1RF1RG_1RB0RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_0RC0RF_1LF1LG_1LB0LF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA0LF_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA0RF_0RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1RB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1LB_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RG1LA_0LG1RB_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LG1RA_0RG1LB_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0RB0LC_1RG1RB_1RE1RE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0LB0RC_1LG1LB_1LE1LE_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1RD0LE_0RC0LF_1RG0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_1LD0RE_0LC0RF_1LG0RC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0LG0RB_1RF0LC_1RA0RE_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_0RG0LB_1LF0RC_1LA0LE_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LD_1RE0LC_1RB0RD_0RG1RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RD_1LE0RC_1LB0LD_0LG1LF_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RD1LE_1RF0LE_0RG0RD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LD1RE_1LF0RE_0LG0LD_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_13 : ~halts (TM_from_str "1RB---_1LC1RC_1LF0LD_1RE0LG_1RE0RF_1RA1RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RF0RD_1LE0RG_1LE0LF_1LA1LF_0RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1RF0RB_1RG1LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1LF0LB_1LG1RD_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_15 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LC_1RF1LE_1RA0RB_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RC_1LF1RE_1LA0LB_1RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_16 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_0LE0LC_1RE0RB_1LB1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF0RD_0RE0RC_1LE0LB_1RB1LG_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_17 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE1LD_1LA0LG_0RE1RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0RE1RD_1RA0RG_0LE1LC_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2919_18 : ~halts (TM_from_str "1RB---_1LC1RG_0LE1RD_0LF0RB_1RF0LC_0LG0LB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RE1LD_0RF0LB_1LF0RC_0RG0RB_0LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_19 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LD_1LE0LE_1RF0LC_0RA0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LD0RD_1RE0RE_1LF0RC_0LA0LD_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_20 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_0LB1RE_1LD1RF_0RG0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_0RB1LE_1RD1LF_0LG0LA_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_0LE0LE_1LB0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LF_0RE0RE_1RB0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_22 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1LE0RF_1RE1RF_1LB1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LA_1RE0LF_1LE1LF_1RB1RG_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2919_23 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1RE0RF_1LE1LA_1LB1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LA_1LE0LF_1RE1RA_1RB1RG_0LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2919_24 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RG_0RE1RE_1LE1RB_0RC0LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LG_0LE1LE_1RE1LB_0LC0RB_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
