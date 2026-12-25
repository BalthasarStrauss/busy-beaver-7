(* CTL7D_219.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 219) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB1LE_0LG1RF_0RE0LE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_0LB1RE_0RG1LF_0LE0RE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_0RB1LE_0LG1RF_1LE0RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_0LB1RE_0RG1LF_1RE0LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_1RG1LE_0RF0LD_0LC0LE_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_1LG1RE_0LF0RD_0RC0RE_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RA_0LF0LE_0RG0LF_0LE1LD_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LA_0RF0RE_0LG0RF_0RE1RD_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RF_1LE0RB_1LA0LF_1LG1LC_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LF_1RE0LB_1RA0RF_1RG1RC_0RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RF_1RA0LE_0LG0LD_1RA0LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LF_1LA0RE_0RG0RD_1LA0RA_0RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_08 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LG_1RE0LG_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RG_1LE0RG_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_09 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RC_1LE1RG_1RB0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD1LC_1RE1LG_1LB0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_10 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LE_1LA0RE_1RF0RD_1LG0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD0RE_1RA0LE_1LF0LD_1RG0LB_1RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_11 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LG_1LA1LE_1LC0RF_1LG0RB_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RG_1RA1RE_1RC0LF_1RG0LB_0RE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_12 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_0RG0LB_0LF1LG_0RC0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_0LG0RB_0RF1RG_0LC0RE_0RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_1RA0LE_0RG0LF_1LB1RC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_1LA0RE_0LG0RF_1RB1LC_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_0LC0LE_0RF1RA_0LG0RF_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LG_0RC0RE_0LF1LA_0RG0LF_0LC0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_15 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0LE0LC_0RF0LD_1RG0RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0RE0RC_0LF0RD_1LG0LA_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_16 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LE_1LG1LE_1LF0RB_1LC1LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RE_1RG1RE_1RF0LB_1RC1RD_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_17 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RE_0LE0LD_1RF0LG_0RB1RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LE_0RE0RD_1LF0RG_0LB1LA_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_18 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RG_1RG1LB_1LF0LE_0LC0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LG_1LG1RB_1RF0RE_0RC0RF_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_19 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RA_1LE1LF_0RB0LD_1LG0LD_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LA_1RE1RF_0LB0RD_1RG0RD_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_20 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RA_1LE1LF_0RB0LD_1LG0LD_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD1LA_1RE1RF_0LB0RD_1RG0RD_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_21 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0LG1RE_1LB0RD_0RB1LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LA_0RG1LE_1RB0LD_0LB1RD_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_22 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RG1LE_1LD0LF_1RC0RD_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LA_1LG1RE_1RD0RF_1LC0LD_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_23 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RA_1RG1LE_1LD0LF_1RC0RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LA_1LG1RE_1RD0RF_1LC0LD_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_219_24 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_1RB1LE_0LA1LF_1LE0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_1LB1RE_0RA1RF_1RE0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
