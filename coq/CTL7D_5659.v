(* CTL7D_5659.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5659) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_00 : ~halts (TM_from_str "1RB---_0LC0LE_0LG1RD_1RE0LF_1LD0RA_0LE1LB_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0RG1LD_1LE0RF_1RD0LA_0RE1RB_0LE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LC1LA_1LE1RF_1LB1RE_1LF0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0RC1RA_1RE1LF_1RB1LE_1RF0LG_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LE0RF_1LC0RA_0RG1LG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RE0LF_1RC0LA_0LG1RG_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_0LB0RA_0RG1LE_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_0RB0LA_0LG1RE_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0RE1LB_1RB0RE_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_0LE1RB_1LB0LE_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RB1LD_0RE0LE_1LC0RF_0LD1RA_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LB1RD_0LE0RE_1RC0LF_0RD1LA_1LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_06 : ~halts (TM_from_str "1RB---_0LC1LF_1LA0RD_1LE1RD_1LB1LF_1RC1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RA0LD_1RE1LD_1RB1RF_1LC1RG_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_07 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0LD_0LC0RE_1RF0LD_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1RE0RD_0RC0LE_1LF0RD_0LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_08 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1RD_1LE0RC_0RB0LF_1LD0RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LG1LD_1RE0LC_0LB0RF_1RD0LA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_09 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LA_1LE1LB_1LA1LF_0RG0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RA_1RE1RB_1RA1RF_0LG0RG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_10 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1LD_0RE0LG_1LF1RE_1LA1LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD1RD_0LE0RG_1RF1LE_1RA1RD_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_1LE0RA_0RG1LF_1LB1LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_1RE0LA_0LG1RF_1RB1RG_0RD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_12 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_0RE1LF_1LF---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_0LE1RF_1RF---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RB_0LD0RE_1RC1LE_1LG0LE_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LB_0RD0LE_1LC1RE_1RG0RE_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RG_1LD1LE_0LE1RA_0RB1LB_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LG_1RD1RE_0RE1LA_0LB1RB_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_15 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RD_1LE1RD_1RB1LF_1LA1LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LD_1RE1LD_1LB1RF_1RA1RG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_16 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LD_1RE1LF_1LD0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0RD_1LE1RF_1RD0RG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_17 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RB_1LE0LC_1LD0LF_0RD0LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LB_1RE0RC_1RD0RF_0LD0RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_18 : ~halts (TM_from_str "1RB---_1LB1LC_0LD1RE_0RA1LF_1RD0RE_1LG1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD1LE_0LA1RF_1LD0LE_1RG1RE_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_19 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0RD_1LE1RD_1RG1LF_0LA1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RE0LD_1RE1LD_1LG1RF_0RA1RB_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_20 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0LD_0RE1RF_0RD1RF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0RD_0LE1LF_0LD1LF_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_21 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0LD_0RF1RF_0RD1RF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0RD_0LF1LF_0LD1LF_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_22 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_0RE1LD_1RF1RB_0LF1RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_0LE1RD_1LF1LB_0RF1LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_23 : ~halts (TM_from_str "1RB---_1LC0RD_0LC0LD_1RE0RA_1RF0RG_1LF0RE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RC0RD_1LE0LA_1LF0LG_1RF0LE_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5659_24 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_0LC0RB_0LF0LA_1LB1LG_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1LB_0RC0LB_0RF0RA_1RB1RG_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
