(* CTL7D_182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RD_0LE0LC_0RG0LF_1LD0LD_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LD_0RE0RC_0LG0RF_1RD0RD_1LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE1RA_1LG0LF_1RA0LB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_0RE1LA_1RG0RF_1LA0RB_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE1RA_1LG0LF_1RA1LD_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_0RE1LA_1RG0RF_1LA1RD_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_1RE0LE_0LB1LF_0RD0LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_1LE0RE_0RB1RF_0LD0RD_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_05 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1LG0LF_1LC1LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_1RG0RF_1RC1RE_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_06 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0RF_1LE0LF_1LG0LF_0LG1RB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0LF_1RE0RF_1RG0RF_0RG1LB_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_07 : ~halts (TM_from_str "1RB---_0RC0RB_0LC1RD_1RE0RC_1LF1LB_1LG1LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RC1LD_1LE0LC_1RF1RB_1RG1RF_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_08 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LE_1LD0RC_0LF1LE_0LG0LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RE_1RD0LC_0RF1RE_0RG0RE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LE0LA_0LF0LC_0RA1LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_0RE0RA_0RF0RC_0LA1RG_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_10 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RF_0LE0RB_0LA1LF_1LE0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LF_0RE0LB_0RA1RF_1RE0RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_11 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LF_1RE0LA_1LF0RG_1LC0LE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD0RF_1LE0RA_1RF0LG_1RC0RE_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_12 : ~halts (TM_from_str "1RB---_0RC0RD_0LC1LD_1RE0LF_1RA0RE_1LB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RC1RD_1LE0RF_1LA0LE_1RB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LA_1RE0LC_1RB1LF_1LC0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RA_1LE0RC_1LB1RF_1RC0RG_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RA_0LE0RG_0RA1LF_0LD1LC_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LA_0RE0LG_0LA1RF_0RD1RC_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_15 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RD_0LE0RG_0RA1LF_0LD1LC_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LD_0RE0LG_0LA1RF_0RD1RC_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_16 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_1LE0LC_1LF0LB_0RC0LA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_1RE0RC_1RF0RB_0LC0RA_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_17 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RD_0LE1LA_0LF1LF_1RG1LE_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LD_0RE1RA_0RF1RF_1LG1RE_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_18 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RD_0LE1LA_0LF1LF_1RG1LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LD_0RE1RA_0RF1RF_1LG1RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_19 : ~halts (TM_from_str "1RB---_0RC0RE_1LC1LD_0RD0LE_1RA0LF_1LG1LF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RC1RD_0LD0RE_1LA0RF_1RG1RF_0RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_20 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LC_1LE0RF_1RG0LF_1RA1LB_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RC_1RE0LF_1LG0RF_1LA1RB_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_21 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE0RF_1RF0LC_0RB0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE0LF_1LF0RC_0LB0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_22 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LE_0LC0RG_1LF0LF_1RD0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RE_0RC0LG_1RF0RF_1LD0RE_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_23 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_0LE1LC_0RG1LF_1RC0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_0RE1RC_0LG1RF_1LC0RF_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_182_24 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE0LF_1LA0LF_0LG0LD_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE0RF_1RA0RF_0RG0RD_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
