(* CTL7D_001.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_001_00 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD0LG_0RG1RF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LE_1LF0RC_0RD0RG_0LG1LF_1LB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_01 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_02 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_03 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_04 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_05 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_06 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_07 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_08 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_09 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_10 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_11 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_12 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_13 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_14 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_15 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_16 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_17 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1LF1RE_1RD1RG_0RD0LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1RF1LE_1LD1LG_0LD0RC_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA0LA_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA0RA_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA0LE_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA0RE_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA0LG_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA0RG_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_21 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA0RD_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA0LD_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_22 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA0RG_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA0LG_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_23 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1LA_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1RA_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_001_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1LB_1RG1LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1RC_0RE0RC_1LA1RB_1LG1RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
