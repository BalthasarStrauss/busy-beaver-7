(* CTL7D_5557.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0LD_0LE0RC_1LC0LD_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LF0RD_0RE0LC_1RC0RD_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LA1LD_1LE0LB_0RF0RE_1LB1RF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RA1RD_1RE0RB_0LF0LE_1RB1LF_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1RD_1LC0RB_0LF0LA_1LD1LG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RE1LD_1RC0LB_0RF0RA_1RD1RG_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LC0LF_0RB0LC_0LG1RF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1RC0RF_0LB0RC_0RG1LF_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_04 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RF_1LE---_0LE1RA_1LF0RB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD0LF_1RE---_0RE1LA_1RF0LB_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_05 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_0LE0RG_1LG0LF_1RA1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_0RE0LG_1RG0RF_1LA1LA_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RD_1LE1LB_0LD1LF_0LF1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LD_1RE1RB_0RD1RF_0RF1LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0LD1RA_1LE1LC_0LB0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_0RD1LA_1RE1RC_0RB0LG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_08 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LA_1LE1RE_1LF0LF_1LB0RB_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RA_1RE1LE_1RF0RF_1RB0LB_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_09 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LA_1LE0LB_0RG0LF_1LE0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RA_1RE0RB_0LG0RF_1RE0RE_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RC_0LE1LA_1LF1LC_0RB0LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LC_0RE1RA_1RF1RC_0LB0RG_0RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_11 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RE_1RB1LE_0LA0LF_0LG1LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LE_1LB1RE_0RA0RF_0RG1RG_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_12 : ~halts (TM_from_str "1RB---_1LC0LB_1LG1LD_0RD0RE_0RB1RF_1RA1RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RG1RD_0LD0LE_0LB1LF_1LA1LE_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_13 : ~halts (TM_from_str "1RB---_1LC0LF_0RD1LB_0RE0RE_0RA1RE_1RA0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD1RB_0LE0LE_0LA1LE_1LA0RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1RD_0RC0RB_1RA1LF_1LA0LB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0RE1LD_0LC0LB_1LA1RF_1RA0RB_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_15 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0RF0RE_1LE0RF_1RA0RD_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1RB_0LF0LE_1RE0LF_1LA0LD_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_16 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_0LE0LB_0LG1LF_0LD0LF_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_0RE0RB_0RG1RF_0RD0RF_0LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_17 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0RD_1RC1LA_1LG1LF_1RE1LD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0LD_1LC1RA_1RG1RF_1LE1RD_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_18 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB1LG_0LC0LF_1RG0RA_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE1RD_1LB1RG_0RC0RF_1LG0LA_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_19 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_0LE0RE_1RF0RA_1LG1RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF0RD_0RE0LE_1LF0LA_1RG1LE_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_20 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LG_1RB0LF_0LC0RA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1RE1RG_1LB0RF_0RC0LA_0LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_21 : ~halts (TM_from_str "1RB---_1LC0RD_0LC1RB_0RE0RB_1LF0RG_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC1LB_0LE0LB_1RF0LG_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_22 : ~halts (TM_from_str "1RB---_1LC0RF_0RB0LD_0RE1LE_0LF0LG_1RE1RA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LB0RD_0LE1RE_0RF0RG_1LE1LA_0RC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_23 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0LD_1LE0RE_0RB0LC_1RB1LA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG0RD_1RE0LE_0LB0RC_1LB1RA_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5557_24 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE0RB_0LC0RC_0RG1RB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_1RE0LB_0RC0LC_0LG1LB_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
