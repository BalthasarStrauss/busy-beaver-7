(* CTL7D_200.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 200) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_00 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0LB_1RE0RE_1RA1RF_1RG0LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RD0RB_1LE0LE_1LA1LF_1LG0RG_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_01 : ~halts (TM_from_str "1RB---_1LC1RC_1RA0LD_1RE1LF_1RD0RG_1RB1LD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LA0RD_1LE1RF_1LD0LG_1LB1RD_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_02 : ~halts (TM_from_str "1RB---_1LC1RC_1RA0LD_1RE1LG_1RE0RF_0LC1RF_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LA0RD_1LE1RG_1LE0LF_0RC1LF_0RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_03 : ~halts (TM_from_str "1RB---_1LC1RC_1RA0LD_1RE1LG_1RE0RF_0LC1RF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LA0RD_1LE1RG_1LE0LF_0RC1LF_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RG0LD_1RE0LF_1RE1RA_1LG1LD_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LG0RD_1LE0RF_1LE1LA_1RG1RD_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_05 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RC_0LB1LF_1LD0LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LC_0RB1RF_1RD0RG_0LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_06 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RC_0LB1LF_1LD0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LC_0RB1RF_1RD0RG_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LD1LC_0RE1LF_1LA0LB_0RE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD1RC_0LE1RF_1RA0RB_0LE1LG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LD1LC_1RE1LF_1RD0LC_1RE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD1RC_1LE1RF_1LD0RC_1LE1LG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_09 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1RB_1LE0RC_0LB1LF_1LD0LG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1LB_1RE0LC_0RB1RF_1RD0RG_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_10 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1RB_1LE0RC_0LB1LF_1LD0LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1LB_1RE0LC_0RB1RF_1RD0RG_0LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_11 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1RB_1LE0RC_0LB1LF_1LD0LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1LB_1RE0LC_0RB1RF_1RD0RG_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_12 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_1RC0RF_1LD1LF_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_1LC0LF_1RD1RF_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0LD_1RE0RF_0LF1RA_1RG1LC_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0RD_1LE0LF_0RF1LA_1LG1RC_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_14 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0LD_1RE0RF_0LF1RA_1RG1LC_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF0RD_1LE0LF_0RF1LA_1LG1RC_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_15 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LA_1LE0RC_1LG0LF_1LG0LB_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LD1RA_1RE0LC_1RG0RF_1RG0RB_0LD1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_16 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_0LC0RA_0RB1RF_1RG0RC_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_0RC0LA_0LB1LF_1LG0LC_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_17 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1RE1LF_0RB0LG_1LD1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1LE1RF_0LB0RG_1RD1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_18 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1RE1LF_0RB0LG_1LD1LG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1LE1RF_0LB0RG_1RD1RG_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LD_0LE1LC_0LF0RC_0RG0RA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RD_0RE1RC_0RF0LC_0LG0LA_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_20 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1LE0LG_1RF0LD_0RG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_1RE0RG_1LF0RD_0LG0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_21 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_1LE0LG_1RF0LD_0RG1RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_1RE0RG_1LF0RD_0LG1LC_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_22 : ~halts (TM_from_str "1RB---_1LC1RE_0LF1LD_0RB0LD_0RG1RB_1LD1LF_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RF1RD_0LB0RD_0LG1LB_1RD1RF_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_200_23 : ~halts (TM_from_str "1RB---_1LC1RE_0RB0LD_1LC1LB_1RF0RF_0LC0RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LB0RD_1RC1RB_1LF0LF_0RC0LG_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_200_24 : ~halts (TM_from_str "1RB---_1LC1RE_0RF0LD_0LE0LC_1RA0RF_1RG0LD_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LF0RD_0RE0RC_1LA0LF_1LG0RD_0LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
