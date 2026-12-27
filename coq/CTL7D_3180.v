(* CTL7D_3180.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3180) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RE1RD_1LA1RC_1RF0RA_1LG1LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE1LD_1RA1LC_1LF0LA_1RG1RF_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RF1LD_1LE0RE_0LF1RG_0RA1LC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF1RD_1RE0LE_0RF1LG_0LA1RC_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_1RB1LA_1LB0RF_1RC0RE_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG1RD_1LB1RA_1RB0LF_1LC0LE_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RB_1RF0LC_1RG1RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LB_1LF0RC_1LG1LB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LC1LA_1RB0LE_0RG1RE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RC1RA_1LB0RE_0LG1LE_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_05 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1LD_0LE0RB_1LF1RC_1LA0RD_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RC1RD_0RE0LB_1RF1LC_1RA0LD_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RE1LD_1RB0LC_1RC0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_0LE1RD_1LB0RC_1LC0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_07 : ~halts (TM_from_str "1RB---_1LC1LD_0LD1LA_1LE0LC_1RF0LD_0RG0RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RD1RA_1RE0RC_1LF0RD_0LG0LE_1RB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_08 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1LD_1LC0RG_0LF0RD_1RG0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RE1RD_1RC0LG_0RF0LD_1LG0RC_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_09 : ~halts (TM_from_str "1RB---_1LC1RA_1RC0RD_1RE1LC_1LF0RB_0LC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LC0LD_1LE1RC_1RF0LB_0RC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_10 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1RB_1RC0RA_1RG0LF_0RG0LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1LB_1LC0LA_1LG0RF_0LG0RE_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_11 : ~halts (TM_from_str "1RB---_1LC1RD_1RE0LD_1LB1LC_0RG0RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LE0RD_1RB1RC_0LG0LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA1LG_1RB0RF_1RE0RD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1RA1RG_1LB0LF_1LE0LD_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_13 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LE0RB_1RA0LF_1LG0LE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RE0LB_1LA0RF_1RG0RE_1LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_0RC0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_0LC0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_15 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0RF0LE_0LG0RA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0LF0RE_0RG0LA_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_16 : ~halts (TM_from_str "1RB---_1LC1RG_0RA1LD_1LE0LE_0LF1LD_0RA0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LA1RD_1RE0RE_0RF1RD_0LA0RC_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_17 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1LD_1RC1RE_0LF0LE_0LD0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LF1RD_1LC1LE_0RF0RE_0RD0LA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_18 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LF1LC_0RG0LC_1RE1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_1RF1RC_0LG0RC_1LE1LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_19 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RA_1LE1RG_1RF1LG_1RD0RE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LA_1RE1LG_1LF1RG_1LD0LE_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_20 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LD0LE_1RD1LF_0LA0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RD0RE_1LD1RF_0RA0RF_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_21 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RA_1RF1LB_1LB0RD_0LD0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LA_1LF1RB_1RB0LD_0RD0LG_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RA0RG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LA0LG_0RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_23 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1RE0RA_1LB0LF_1LE0RG_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1LE0LA_1RB0RF_1RE0LG_1LG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3180_24 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RC_1LE0RG_1RB0LF_1LE0LE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LC_1RE0LG_1LB0RF_1RE0RE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
