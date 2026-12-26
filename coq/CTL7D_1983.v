(* CTL7D_1983.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1983) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_1LB1LE_1RF0LB_0RA0RD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_1RB1RE_1LF0RB_0LA0LD_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LF_1RF1LB_0LF0LB_1RA1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RF_1LF1RB_0RF0RB_1LA1LG_1RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_0RE0LE_1LF0LC_1LB0LA_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_0LE0RE_1RF0RC_1RB0RA_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_03 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RD_1LE0RE_1LB0LA_0LC0LG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LD_1RE0LE_1RB0RA_0RC0RG_0RC0LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_04 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RE0LD_0LB0RF_1RF1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LE0RD_0RB0LF_1LF1RG_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_05 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0LE0RC_1LF1LB_0LA1LE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0RE0LC_1RF1RB_0RA1RE_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_06 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0LE1LA_0LF1LE_1RB1LD_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0RE1RA_0RF1RE_1LB1RD_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0LE0LD_1RE0RF_1LA1RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LF_0RE0RD_1LE0LF_1RA1LB_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG0LC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG0RC_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_1LG1RE_1RB1LF_0LA0LD_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_1RG1LE_1LB1RF_0RA0RD_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_10 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RA_1RG0LE_1LD0LF_1LE1LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LA_1LG0RE_1RD0RF_1RE1RE_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_11 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1RF0LE_1RD0LD_0RC1LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1LF0RE_1LD0RD_0LC1RE_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_12 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1RE0LG_1LF1RE_0LA0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1LE0RG_1RF1LE_0RA0RG_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RE_1RD1LE_0RG0LF_1RA0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LE_1LD1RE_0LG0RF_1LA0RE_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_14 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RF_1RE0RF_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LF_1LE0LF_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_15 : ~halts (TM_from_str "1RB---_1RC0RD_1RD0RF_1RE1RF_1LF1RA_1RC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD0LF_1LE1LF_1RF1LA_1LC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_16 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_0RE0LC_1LB1LA_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_0LE0RC_1RB1RA_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0LF0LE_0LC0LE_1RD0RA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0RF0RE_0RC0RE_1LD0LA_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LE0LD_0LF1LG_1RA0LF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1RE0RD_0RF1RG_1LA0RF_1RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_19 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0LB0LE_1LB1LC_1RB0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LD_0RB0RE_1RB1RC_1LB0LG_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_20 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0LE0LC_1LA0LD_1RG1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LD_0RE0RC_1RA0RD_1LG1LA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_21 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RG_1RE0RG_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LG_1LE0LG_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_22 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LG_0RE1RD_1LF1RE_0LC1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RG_0LE1LD_1RF1LE_0RC1RG_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_23 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1LG_0RE0LB_1LF1RE_1RD0LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1RG_0LE0RB_1RF1LE_1LD0RG_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1983_24 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_0LE0LB_1LF1LC_0LA1RG_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LF_0RE0RB_1RF1RC_0RA1LG_0LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
