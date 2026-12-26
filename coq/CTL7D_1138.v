(* CTL7D_1138.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1138) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LC1LC_0RF1LC_1RG0RC_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_0RC1RC_0LF1RC_1LG0LC_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RG0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LG0LG_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_0LE0LF_1LF1RA_1RG0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_0RE0RF_1RF1LA_1LG0LA_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA0LF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA0RF_1LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0LG_0LF0LC_0RA1RB_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0RG_0RF0RC_0LA1LB_0RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_1RD1LA_0LG1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_1LD1RA_0RG1LB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1RC_1RE1LD_1RF1LF_1RG0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1LC_1LE1RD_1LF1RF_1LG0RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_0LE0LC_1LF0LA_1RB0RD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_0RE0RC_1RF0RA_1LB0LD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_08 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1LC0LD_1RA1RF_0RG1RG_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1RC0RD_1LA1LF_0LG1LG_1LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_09 : ~halts (TM_from_str "1RB---_1LC1LC_1LD1LB_1LE0LC_1RE0RF_1RA0RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_1RD1RB_1RE0RC_1LE0LF_1LA0LG_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_10 : ~halts (TM_from_str "1RB---_1LC1LC_1RE0LD_0RB1LG_0RG1LF_0LC1LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RC_1LE0RD_0LB1RG_0LG1RF_0RC1RF_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_11 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LB_1RE1RG_1RA1LB_1RD1LD_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RB_1LE1LG_1LA1RB_1LD1RD_0LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1LB_0RE1RF_1RA1RD_1LB0RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD1RB_0LE1LF_1LA1LD_1RB0LE_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_13 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LC1LG_1RB1RF_1RC0RC_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RC1RG_1LB1LF_1LC0LC_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_14 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1RF_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_15 : ~halts (TM_from_str "1RB---_1LC1RB_1LD1RD_0LF0RE_0RB1LC_1LG0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RD1LD_0RF0LE_0LB1RC_1RG0RC_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_16 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1LD_1LE0LB_1LC0LE_1RG1RF_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LF1RD_1RE0RB_1RC0RE_1LG1LF_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_17 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1LD_1RE0LG_0RF1LE_1RA0LF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LD1RD_1LE0RG_0LF1RE_1LA0RF_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_18 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0LE_0RG1RF_1LG0RB_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD0RE_0LG1LF_1RG0LB_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_0RA0LC_1RA0RF_1LC1RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RC_0LA0RC_1LA0LF_1RC1LG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_20 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_0RA0LC_1LC0RG_1RF0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RF0RD_0LA0RC_1RC0LG_1LF0LC_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_21 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LE0LC_1RB0LC_0LG1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RE0RC_1LB0RC_0RG1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_22 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0LD_1RE0LG_1RB1LE_0LE0RC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LF0RD_1LE0RG_1LB1RE_0RE0LC_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_23 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_0LF0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_0RF0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1138_24 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE1RC_0LF0RG_1LB0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE1LC_0RF0LG_1RB0RC_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
