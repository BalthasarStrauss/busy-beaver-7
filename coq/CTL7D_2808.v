(* CTL7D_2808.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2808) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RE1LD_1LE0LE_0LF1LD_0RA0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE1RD_1RE0RE_0RF1RD_0LA0RC_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_0LF0LE_0LB1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_0RF0RE_0RB1LF_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_03 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RE_0LA1LD_1RF1LE_1LB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0RD0LE_0RA1RD_1LF1RE_1RB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_04 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RF_1LD0LE_1RB1RA_0RG1RC_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LF_1RD0RE_1LB1LA_0LG1LC_0RE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1RE0LE_1RC1LD_1RG0RA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LF_1LE0RE_1LC1RD_1LG0LA_1LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LB1LE_1RC0RB_1RA0RG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_0RB1RE_1LC0LB_1LA0LG_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_07 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0RB_1LE1RA_1LF0LF_0LG0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0LB_1RE1LA_1RF0RF_0RG0RE_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RF_1RE0LA_1LB0LE_0RG0RA_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LF_1LE0RA_1RB0RE_0LG0LA_0LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_09 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RB_0LE0RA_1RE1LF_1LB0LG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LB_0RE0LA_1LE1RF_1RB0RG_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LD_1RE0RF_1LB0RG_1RA0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1RD_1LE0LF_1RB0LG_1LA0RG_0RF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_11 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1RE0RA_1LF1RD_1LG0LD_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1LE0LA_1RF1LD_1RG0RD_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_12 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0RG_1LE0LD_1LG1LF_0LD0LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0LG_1RE0RD_1RG1RF_0RD0RF_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2808_13 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RB_1RE0RG_1LF0LE_0LB0LE_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LB_1LE0LG_1RF0RE_0RB0RE_1RC0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_14 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_0RG0RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_0LG0LA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_15 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RF_1LE0LE_1RB0LD_0RG0RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LF_1RE0RE_1LB0RD_0LG0LE_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_16 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LE_1LC0RA_1RF0LC_1RG1RA_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0RE_1RC0LA_1LF0RC_1LG1LA_1RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LG0LE_1LF0LB_0RG0LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RG0RE_1RF0RB_0LG0RD_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_18 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1LE0LD_0LF1LE_1RA0LF_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LG_1RE0RD_0RF1RE_1LA0RF_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_19 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0RC_1LE1LD_0RF0LC_0RA1RF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0RD0LC_1RE1RD_0LF0RC_0LA1LF_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0LF0LE_1LD0LD_1RA1RC_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_0RF0RE_1RD0RD_1LA1LC_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_21 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_1LE0RB_1LF0LD_1RC1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_1RE0LB_1RF0RD_1LC1RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_22 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1LE0RB_1RF1LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1RE0LB_1LF1RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2808_23 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RF_0RE0LB_1RA0LC_0RG1RB_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LF_0LE0RB_1LA0RC_0LG1LB_0LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2808_24 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RA_1RA1LE_0LG0LF_0LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LA_1LA1RE_0RG0RF_0RD0RG_1RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
