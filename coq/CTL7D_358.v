(* CTL7D_358.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 358) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_00 : ~halts (TM_from_str "1RB---_0RC1LF_0LD1RD_1RE0RE_1LB0LA_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0RD1LD_1LE0LE_1RB0RA_1LD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_01 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1LE1RE_1LF0LC_0LA0LD_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1RE1LE_1RF0RC_0RA0RD_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_02 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LF_0RE0RF_1LA0RG_1LC0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RF_0LE0LF_1RA0LG_1RC0RG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RG_0LE0LD_1RF0LC_1RE0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LG_0RE0RD_1LF0RC_1LE0RE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_04 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1LE0LD_1RF0LD_1RB0RE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LA_1RE0RD_1LF0RD_1LB0LE_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE1RB_1LE1RF_1RG0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE1LB_1RE1LF_1LG0RC_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_06 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RE_1LE0LG_1RF0LD_0LE0RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LE_1RE0RG_1LF0RD_0RE0LB_1LB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_07 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RF_1LC1LE_1RA0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RC_1RE1LF_1RC1RE_1LA0LG_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_08 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RF_1LC1LE_1RA0RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RC_1RE1LF_1RC1RE_1LA0LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_09 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0RG_0LF0LD_1LA1LB_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0LG_0RF0RD_1RA1RB_1RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_10 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RB_1RE1RA_1LF1LE_0RG0LF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LB_1LE1LA_1RF1RE_0LG0RF_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_11 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1LD_1LE0RB_1RB1LF_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1RD_1RE0LB_1LB1RF_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_12 : ~halts (TM_from_str "1RB---_0RC1RD_1RD1LG_0RE0RB_0LF0LC_1RG1LA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD1RG_0LE0LB_0RF0RC_1LG1RA_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_13 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RB_0LE0LD_1LF1RA_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LB_0RE0RD_1RF1LA_1LG0RF_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LG_1RE0LC_1RF0RD_1RC0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RG_1LE0RC_1LF0LD_1LC0LA_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_15 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_0LE0LG_1LF0RC_0RB0LD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_0RE0RG_1RF0LC_0LB0RD_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_16 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RA_1LE0LE_1RF1LD_0RC1RD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LA_1RE0RE_1LF1RD_0LC1LD_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_17 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LG_0RE1LC_1RF0RA_0RG1RE_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RG_0LE1RC_1LF0LA_0LG1LE_0RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_18 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LA_1RE1LD_0RF0LG_0RB0RE_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD0RA_1LE1RD_0LF0RG_0LB0LE_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_19 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LD_1RG0LE_0LF0RC_1LA0LC_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0RD_1LG0RE_0RF0LC_1RA0RC_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_20 : ~halts (TM_from_str "1RB---_1LC---_1LE0RD_1RB1RC_0LF1LC_0LG0RC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1RE0LD_1LB1LC_0RF1RC_0RG0LC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_21 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1RB0LF_1LF1RE_0RA0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE1RD_1LB0RF_1RF1LE_0LA0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_22 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LC_1LE1RA_1RG1LF_0RB0LA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0RC_1RE1LA_1LG1RF_0LB0RA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_23 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_0RB0LE_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_0LB0RE_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_358_24 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_0LC1LC_1RF1LA_0RG1RF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_0RC1RC_1LF1RA_0LG1LF_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
