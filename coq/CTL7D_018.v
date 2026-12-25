(* CTL7D_018.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 18) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_00 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RA_1LA0RA_1LG0LF_1LB0LE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LA_1RA0LA_1RG0RF_1RB0RE_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_01 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RD_1LB1RF_0LB0LD_1RG1RC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1LD_1RB1LF_0RB0RD_1LG1LC_0LD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RE_1LE0LG_0LF1LE_1RB1LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LE_1RE0RG_0RF1RE_1LB1RD_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RE_1LE0LG_0LF1LE_1RB1LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LE_1RE0RG_0RF1RE_1LB1RD_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RE_1RE0LG_0LF1LE_1RB1LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LE_1LE0RG_0RF1RE_1LB1RD_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_05 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RG_1RE0RB_1RF0LG_1LF1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD0LG_1LE0LB_1LF0RG_1RF1RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RB_1RE1LG_0LF1RA_1LG1LF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LB_1LE1RG_0RF1LA_1RG1RF_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_018_07 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RC_0LE0RF_1LF0LB_1RG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LC_0RE0LF_1RF0RB_1LG1RF_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE1RB_1LC1LB_0LG0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1LE1LB_1RC1RB_0RG0LG_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_018_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1RE0LD_1LB0RA_0LB1LC_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1LE0RD_1RB0LA_0RB1RC_1LB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_10 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE1RB_1LC0LF_1LC1LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_1LE1LB_1RC0RF_1RC1RB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1LE_1RE1LF_1RF1RA_0LD0RB_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1RE_1LE1RF_1LF1LA_0RD0LB_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_12 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0LA_0LE1LE_1RF1LD_0RD0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0RA_0RE1RE_1LF1RD_0LD0LG_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_13 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0LA_0LE1LE_1RF1LD_1RF0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0RA_0RE1RE_1LF1RD_1LF0LG_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RA_1RE0LG_1LF1RD_0LG0LF_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LA_1LE0RG_1RF1LD_0RG0RF_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_15 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RE_1LD0LE_0LF1RB_1RC0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LE_1RD0RE_0RF1LB_1LC0RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_16 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_1RE0LD_1LE0LF_1RB1LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD1LG_1LE0RD_1RE0RF_1LB1RC_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_018_17 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_0RE0LG_1RF0LD_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LA_0LE0RG_1LF0RD_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_018_18 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_1LE1LD_1LA1LF_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_1RE1RD_1RA1RF_1RF0RG_0RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_19 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LF_1LA1RC_1RF0RA_1LC1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RF_1RA1LC_1LF0LA_1RC1RG_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_20 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LF_1LE1RC_1RF0RA_1LC1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RF_1RE1LC_1LF0LA_1RC1RG_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_21 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1LE0RD_0LG1LF_0RG0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1RE0LD_0RG1RF_0LG0RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_22 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LG_0RE0LC_1LA1RD_1RC0RA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RG_0LE0RC_1RA1LD_1LC0LA_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_23 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LD_1LC0LE_1LB1RE_1RG1RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0RD_1RC0RE_1RB1LE_1LG1LA_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_018_24 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RG_1LD1RE_1LC0LF_1RB0LE_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1LG_1RD1LE_1RC0RF_1LB0RE_1RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
