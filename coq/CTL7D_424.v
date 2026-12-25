(* CTL7D_424.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 424) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_00 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LG_1RE1RA_1LF0RG_1RC1LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1RG_1LE1LA_1RF0LG_1LC1RG_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RF0LE_0LD0LB_1RD1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LF0RE_0RD0RB_1LD1LC_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RF0LE_0LD0RB_0RD1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LF0RE_0RD0LB_0LD1LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0LE1RD_0LF0RC_1LB0RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0RE1LD_0RF0LC_1RB0LE_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RG_0RF0LE_1RB0LD_0LG1RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LG_0LF0RE_1LB0RD_0RG1LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_06 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RF_0LE1LD_0LB1LC_0RC1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LF_0RE1RD_0RB1RC_0LC1LF_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_07 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1LE_1RF1LC_0LC1RF_1RG0RE_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1RE_1LF1RC_0RC1LF_1LG0LE_0RF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1LG_1RE0RG_1LF0LE_1RB0LE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1RG_1LE0LG_1RF0RE_1LB0RE_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_1RB0LE_0LG0LF_0LB0LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_1LB0RE_0RG0RF_0RB0RD_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_1LG0LE_0LF1LF_0RD0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_1RG0RE_0RF1RF_0LD0RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_11 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LD_0LD1LE_1LC0LF_1RG0LE_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RD_0RD1RE_1RC0RF_1LG0RE_1LG1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_12 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RG_1LE1RB_1LF0LE_1LG0LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LG_1RE1LB_1RF0RE_1RG0RF_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_13 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RA_1LE0RA_0RG0LF_1RE0LE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD1LA_1RE0LA_0LG0RF_1LE0RE_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_14 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LG_1RE1LA_0RF0RB_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD0RG_1LE1RA_0LF0LB_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_15 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LD_1RE0LC_0LD0RF_0RG1RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RD_1LE0RC_0RD0LF_0LG1LA_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_16 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LF1RE_0RA0LB_0LE1LC_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RF1LE_0LA0RB_0RE1RC_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_17 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1RC0LC_1LF0RA_1RE1LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_1LC0RC_1RF0LA_1LE1RG_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_18 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LE_1LE0LC_1RF0RD_1RA0RG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RE_1RE0RC_1LF0LD_1LA0LG_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_19 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LD0LE_1LA1LF_0LA0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LG_0RD0RE_1RA1RF_0RA0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_20 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LF_0LG0LE_0RC1RF_0LG0RA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RF_0RG0RE_0LC1LF_0RG0LA_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_21 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RC_1LA0LC_1LF0RF_1RB0LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LC_1RA0RC_1RF0LF_1LB0RG_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_424_22 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LF_1LG0LD_0LC1LF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LB_1RE0RF_1RG0RD_0RC1RF_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_23 : ~halts (TM_from_str "1RB---_1RC0RF_0LC0RD_1RE0LF_1LD1RA_0RG0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RC0LD_1LE0RF_1RD1LA_0LG0RG_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_424_24 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_0LE1LD_1RA1LG_0RD0RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_0RE1RD_1LA1RG_0LD0LE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
