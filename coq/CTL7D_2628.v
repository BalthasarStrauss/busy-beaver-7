(* CTL7D_2628.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2628) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_00 : ~halts (TM_from_str "1RB---_0LC0LF_0RE0LD_1LB1LA_1RF0RD_1LC0RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LE0RD_1RB1RA_1LF0LD_1RC0LG_0LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_01 : ~halts (TM_from_str "1RB---_0LC0LF_0RG1LD_0LE0RC_0RF0LA_1LB1RC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_0LG1RD_0RE0LC_0LF0RA_1RB1LC_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_02 : ~halts (TM_from_str "1RB---_0LC0LF_1RA0LD_1LE1LB_1RF1RC_1LD1RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LA0RD_1RE1RB_1LF1LC_1RD1LG_0LF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_03 : ~halts (TM_from_str "1RB---_0LC0RC_0RA1RD_1LE0RG_0LF1LF_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LA1LD_1RE0LG_0RF1RF_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB1LC_1RF0RD_0RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB1RC_1LF0LD_0LG---_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LG_0RA1RF_1LC0RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RG_0LA1LF_1RC0LD_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_06 : ~halts (TM_from_str "1RB---_0LC1LF_0RD1LB_1RE0RF_0RA1RF_1RD0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_0LD1RB_1LE0LF_0LA1LF_1LD0RG_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_07 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1RB0LB_0RF0RD_0RG1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RF1RD_1LB0RB_0LF0LD_0LG1RC_1LA1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_08 : ~halts (TM_from_str "1RB---_0LC1RE_1RA1LD_1RD1LB_1LG0RF_1RC1LA_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1LA1RD_1LD1RB_1RG0LF_1LC1RA_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_0LE0LD_1RF0LC_1LC0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_0RE0RD_1LF0RC_1RC0RE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_10 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RA_1LB0LE_0LD0LF_1LG0RA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LA_1RB0RE_0RD0RF_1RG0LA_1LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RE_1LE1LA_0LA1RC_0RG0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LE_1RE1RA_0RA1LC_0LG0RG_1RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0RA_1LF0RB_1LB0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0LA_1RF0LB_1RB0RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE0LG_1RC0RF_1RD0LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1RE0RG_1LC0LF_1LD0RD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LC_1RE1RD_0LF1RB_0LA1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0RC_1LE1LD_0RF1LB_0RA1RG_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_15 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RD_0LE1RG_1RA0LF_1RG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LD_0RE1LG_1LA0RF_1LG0RC_0LA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_16 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RF_0LE0LD_1RE0LC_1LA0LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LF_0RE0RD_1LE0RC_1RA0RG_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_17 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LD_1RE0LC_0RA1RG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RE0RD_1LE0RC_0LA1LG_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_18 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_0LE0LD_1LF0LA_0LG1RD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LA_0RE0RD_1RF0RA_0RG1LD_0LA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_19 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LC_1RE0LG_0RB0RF_0LC1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RC_1LE0RG_0LB0LF_0RC1LA_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_20 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1LF_0RE1LG_1LA1RD_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RD1RF_0LE1RG_1RA1LD_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_21 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RB_1LC0LA_0LF1LE_0LG0LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LB_1RC0RA_0RF1RE_0RG0RE_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_22 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LE_1LC1RA_1LC1RF_0LC1RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RE_1RC1LA_1RC1LF_0RC1LG_0LF0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_23 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2628_24 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1RB_1RE1RF_1LB0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1LB_1LE1LF_1RB0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
