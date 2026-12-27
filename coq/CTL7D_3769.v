(* CTL7D_3769.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3769) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3769_00 : ~halts (TM_from_str "1RB---_1LC0LD_1LF1LA_1LC1LE_1LD0LG_1RG1RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RF1RA_1RC1RE_1RD0RG_1LG1LE_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_01 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_0RB0RD_1LE1LF_1LG0LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_0LB0LD_1RE1RF_1RG0RF_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_1RE0LC_1LE0RF_0RA0LF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RD1RB_1LE0RC_1RE0LF_0LA0RF_0RD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LF0RD_1RC0RE_1RD1LA_1LG1LF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RF0LD_1LC0LE_1LD1RA_1RG1RF_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3769_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1RE0RC_1RF0RA_1LD0RD_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1LE0LC_1LF0LA_1RD0LD_1RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_05 : ~halts (TM_from_str "1RB---_1LC0RA_1RD0LB_1RE0RC_0LF0RF_1RC0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD0RB_1LE0LC_0RF0LF_1LC0RG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_06 : ~halts (TM_from_str "1RB---_1LC0RB_0LF1LD_1LE0RD_1LA0RF_0LC0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RF1RD_1RE0LD_1RA0LF_0RC0RG_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_07 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LB_1RE0RC_1RF1RE_0RA0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0RB_1LE0LC_1LF1LE_0LA0RG_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_0RC1RA_1LF0LC_1RG0LE_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_0LC1LA_1RF0RC_1LG0RE_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_0RE1RE_0LF0RG_1RA0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_0LE1LE_0RF0LG_1LA0RB_0LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RE1LD_0RA0LF_0RA0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LE1RD_0LA0RF_0LA0RG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0RB_0LF0LG_0RA0LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0LB_0RF0RG_0LA0RF_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_1RE0LC_0RD0RF_1LA0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_1LE0RC_0LD0LF_1RA0LG_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0RG_0LF0RD_1RG0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0LG_0RF0LD_1LG0RC_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_15 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0LD_0RE0LA_1RF1RB_1LD0RB_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF0RD_0LE0RA_1LF1LB_1RD0LB_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_16 : ~halts (TM_from_str "1RB---_1LC1LD_0RD0LB_1RE0LD_1RF0RA_0RG0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LD0RB_1LE0RD_1LF0LA_0LG0LC_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_17 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LB_0RA1LF_1LA1RF_0RC1RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0RB_0LA1RF_1RA1LF_0LC1LG_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3769_18 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1LE0LC_1RC1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1RE0RC_1LC1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_19 : ~halts (TM_from_str "1RB---_1LC1RC_0RE0LD_1RA0LG_0RF0LA_1RG1RC_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LE0RD_1LA0RG_0LF0RA_1LG1LC_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3769_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_1RE1RB_0RF1RG_1RB1LD_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_1LE1LB_0LF1LG_1LB1RD_0LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_21 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE0LD_1RB1RF_0LG1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_1LE0RD_1LB1LF_0RG1LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_22 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1RA0LC_0RF0RF_1RG1RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LB0RD_1LA0RC_0LF0LF_1LG1LB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_23 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RD1LE_0RA1LB_0RE1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LD1RE_0LA1RB_0LE1LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3769_24 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LE0RF_1RD1LB_1RG1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LD0RC_0RE0LF_1LD1RB_1LG1RE_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
