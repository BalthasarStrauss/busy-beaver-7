(* CTL7D_5928.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5928) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1RC1LA_1LG1LF_1LD0RE_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0LD_1LC1RA_1RG1RF_1RD0LE_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_01 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LD_1RF0LG_0RD0RA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1RE1RD_1LF0RG_0LD0LA_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1RC_1LE1RD_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD1LC_1RE1LD_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0LD_1RE0LF_1RB0RA_0LG0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LC0RD_1LE0RF_1LB0LA_0RG0RC_1LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RC1RG_0RG0LF_1LA1LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1LC1LG_0LG0RF_1RA1RG_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LF1LD_1LE0LC_0RB0LG_1RE1LA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF1RD_1RE0RC_0LB0RG_1LE1RA_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_1LE0LB_1RF1LG_0LD0RG_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_1RE0RB_1LF1RG_0RD0LG_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_07 : ~halts (TM_from_str "1RB---_1LC1LB_0LG0RD_0RE1LD_1RF0LD_0RB1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RG0LD_0LE1RD_1LF0RD_0LB1LE_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_08 : ~halts (TM_from_str "1RB---_1LC1LE_0RG1RD_0RF0LB_1LD0LF_1LB1RC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0LG1LD_0LF0RB_1RD0RF_1RB1LC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_09 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0LF0RF_0RF0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0RF0LF_0LF0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_10 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LF0RB_1RD0RA_0LC0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RE0LD_0RF0LB_1LD0LA_0RC0RG_1LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_11 : ~halts (TM_from_str "1RB---_1LC1RB_0RF1LD_0RB1LE_1RF0LG_1RA1RF_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF1RD_0LB1RE_1LF0RG_1LA1LF_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5928_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RD1RE_1RF1LC_0RG1RC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LD1LE_1LF1RC_0LG1LC_0LE1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_13 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_0LE0LF_1RE0RA_0LG1RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_0RE0RF_1LE0LA_0RG1LG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_0RA0LG_1LB1RF_0LF0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_0LA0RG_1RB1LF_0RF0LE_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0RC0LE_0LD0LF_1LB0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_0LC0RE_0RD0RF_1RB0RD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5928_16 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LE1RA_0RC1RF_0LG1LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LB_1RE1LA_0LC1LF_0RG1RG_0LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_17 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LB_0RE0RA_1LF1LB_1LB0LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RB_0LE0LA_1RF1RB_1RB0RE_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_18 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RA_1RE0LB_1LF0LC_0RB0LF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LA_1LE0RB_1RF0RC_0LB0RF_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5928_19 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RE_0LE1RA_1LF1RG_0LE0LD_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LE_0RE1LA_1RF1LG_0RE0RD_1RE0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_20 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0RD0LC_1RF1RA_1LG0RF_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LE_0LD0RC_1LF1LA_1RG0LF_0RE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_21 : ~halts (TM_from_str "1RB---_1RC0RD_0LD---_1LD0RE_1LF0RG_0LF1RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0RD---_1RD0LE_1RF0LG_0RF1LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_22 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LE_0RG1LC_0RA0LF_1RA0LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RE_0LG1RC_0LA0RF_1LA0RD_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1RG0LE_0RG0LF_1LD1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1LG0RE_0LG0RF_1RD1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5928_24 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_1LG0LF_1LA1RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_1RG0RF_1RA1LA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
