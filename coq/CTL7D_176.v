(* CTL7D_176.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 176) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RG_1RE0LF_0LG1RC_1RB0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LG_1LE0RF_0RG1LC_1LB0RD_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_01 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1LC_0RE0LG_0RF1RE_1RC1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD1RC_0LE0RG_0LF1LE_1LC1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_02 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0LF_1LE1RG_1LB0RA_1LC0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_0LD0RF_1RE1LG_1RB0LA_1RC0RG_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_03 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RD_1RG0LE_1RA0LF_0LC1LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LD_1LG0RE_1LA0RF_0RC1RD_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_04 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LD_1RE0LC_1RF0RF_1RG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RD_1LE0RC_1LF0LF_1LG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_05 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RE_0LE1RA_1RG1LF_1LE0LC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0LE_0RE1LA_1LG1RF_1RE0RC_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_06 : ~halts (TM_from_str "1RB---_0LC0LB_1LD0LD_1RE1RG_1LF0RD_1LF0LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1RD0RD_1LE1LG_1RF0LD_1RF0RC_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_07 : ~halts (TM_from_str "1RB---_0LC0LC_1RD1RC_1RE0RC_1LF0RA_0LG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1LD1LC_1LE0LC_1RF0LA_0RG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_08 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0RD_1LB0RA_0RF0LB_0RG1RE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0LD_1RB0LA_0LF0RB_0LG1LE_1LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_09 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0RD_1LB0RF_1RD0LA_0RG0LD_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0LD_1RB0LF_1LD0RA_0LG0RD_0LE1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_10 : ~halts (TM_from_str "1RB---_0LC0LD_1LF1LD_0RE0RG_1RA0LB_1RD0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RF1RD_0LE0LG_1LA0RB_1LD0LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_11 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1RG1LC_1RF1RF_1LG0RF_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LE1RA_1LG1RC_1LF1LF_1RG0LF_0LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_176_12 : ~halts (TM_from_str "1RB---_0LC0LE_0RF0LD_1RE1LC_1LB1RA_1RG0RF_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LF0RD_1LE1RC_1RB1LA_1LG0LF_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_13 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0LD_1RE0RB_1LF0RD_0LG1LE_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RA0RD_1LE0LB_1RF0LD_0RG1RE_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_14 : ~halts (TM_from_str "1RB---_0LC0LE_1LF0RD_1LE0LG_0LF0RF_1RG0RB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RF0LD_1RE0RG_0RF0LF_1LG0LB_1LD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_15 : ~halts (TM_from_str "1RB---_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_16 : ~halts (TM_from_str "1RB---_0LC0LF_1LF1LD_0RE0RG_1RA0LB_1RD0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RF1RD_0LE0LG_1LA0RB_1LD0LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_17 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1RD_1RC0RA_1LB0RE_1RB0LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LE1LD_1LC0LA_1RB0LE_1LB0RG_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_18 : ~halts (TM_from_str "1RB---_0LC0LG_0RE0LD_1LB0LD_0RF0RB_1RG1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0LE0RD_1RB0RD_0LF0LB_1LG1LE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_19 : ~halts (TM_from_str "1RB---_0LC0LG_1RC0RD_1RE0RF_1LF0RA_1LC0LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LC0LD_1LE0LF_1RF0LA_1RC0RG_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_20 : ~halts (TM_from_str "1RB---_0LC0RC_0RF1RD_1LE1RG_0LF1LF_1RC0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LF1LD_1RE1LG_0RF1RF_1LC0RE_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_21 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RG1RD_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LG1LD_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_22 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RG1RD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LG1LD_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_23 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_0RG1RD_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_0LG1LD_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_176_24 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_1RG1RD_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_1LG1LD_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
