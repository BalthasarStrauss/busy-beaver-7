(* CTL7D_3847.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3847) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_00 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LF_1LE0RG_0LF0LD_1RB0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RF_1RE0LG_0RF0RD_1LB0RA_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_01 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0RG_1LD0LE_1LF1LC_0RF0LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD0LG_1RD0RE_1RF1RC_0LF0RG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LB1LA_1LE1RA_1RG0LF_1RE0LE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RB1RA_1RE1LA_1LG0RF_1LE0RE_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_03 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RB_0RD1RE_1RF0LG_1LE0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LB_0LD1LE_1LF0RG_1RE0LA_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_04 : ~halts (TM_from_str "1RB---_1LB0RC_0RF1LD_1RC0LE_0LD1LD_1RG0RD_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0LF1RD_1LC0RE_0RD1RD_1LG0LD_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_05 : ~halts (TM_from_str "1RB---_1LB0RC_1LF1RD_0RE0LE_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1RF1LD_0LE0RE_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1LD_1LA0LC_1RG0RF_1RC1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE1RD_1RA0RC_1LG0LF_1LC1LE_1RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1LE0RC_1RF1RE_1RG0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1RE0LC_1LF1LE_1LG0RD_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3847_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1LB_1RE0LC_1RF0RD_1RA1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD1RB_1LE0RC_1LF0LD_1LA1LG_1LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_09 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_1LA1LG_1RF1RE_1RB0RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_1RA1RG_1LF1LE_1LB0LE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1LB_0RA1RD_0LG1LF_0RF0RB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD1RB_0LA1LD_0RG1RF_0LF0LB_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_11 : ~halts (TM_from_str "1RB---_1LC0LG_0RD1RD_1RA1RE_1LF0RF_1RD1LB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LD1LD_1LA1LE_1RF0LF_1LD1RB_0RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_1LB0RE_1RF0LD_1RD0RF_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_1RB0LE_1LF0RD_1LD0LF_0RD0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RE1RD_1LF0LE_1LD1LA_1RG0LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE1LD_1RF0RE_1RD1RA_1LG0RD_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1LC_1RE0LG_0RF0RG_1LF0RD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD1RC_1LE0RG_0LF0LG_1RF0LD_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_15 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LB_0RE0LC_1RF1LA_0RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RB_0LE0RC_1LF1RA_0LB0LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_16 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_0RE0LB_0LF0RG_1RA0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_0LE0RB_0RF0LG_1LA0RB_0LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1RD_0LE0LC_1RG0RF_1LC0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1LD_0RE0RC_1LG0LF_1RC0RG_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_18 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0RF_1LF1RC_0LG1RG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0LF_1RF1LC_0RG1LG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_19 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RD1LE_1LC0LF_0RG1RA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_1LD1RE_1RC0RF_0LG1LA_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_20 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0RG_0LF0LC_0RA0LF_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0LG_0RF0RC_0LA0RF_0RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0LA1LA_0LG1RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0RA1RA_0RG1LB_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_0LE1RA_0RG0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_0RE1LA_0LG0LG_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_23 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1LE0LB_0LF0LG_0RA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1RE0RB_0RF0RG_0LA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3847_24 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_1RE1LD_1RF1LG_1RA0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RG0RD_1LE1RD_1LF1RG_1LA0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
