(* CTL7D_297.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 297) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1LG0LF_1LC1LE_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_1RG0RF_1RC1RE_1LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_01 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1LE1LF_1LF0LD_1RG0RE_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RF_1RE1RF_1RF0RD_1LG0LE_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_02 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LD1LE_1RF1LA_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RG_0RD1RE_1LF1RA_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_03 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LD_1LC0LE_1LF0RA_1RG0LC_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_0LD0RD_1RC0RE_1RF0LA_1LG0RC_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_04 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LG_1RE0LC_1RF0RD_1LD0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RG_1LE0RC_1LF0LD_1RD0LA_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_05 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RE_0LE0LB_1RA0LF_1RG1LF_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD1LE_0RE0RB_1LA0RF_1LG1RF_0LF0LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RA_1LE0LG_1RF1LF_0LC0RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LA_1RE0RG_1LF1RF_0RC0LE_0RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_07 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LF_1LE0RA_0RC0LD_1LG1RD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RF_1RE0LA_0LC0RD_1RG1LD_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RA_0LE0LG_1RA1LF_1RC0LD_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LA_0RE0RG_1LA1RF_1LC0RD_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_09 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1LE_1RE0RG_0LC0LF_0LG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1RE_1LE0LG_0RC0RF_0RG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_10 : ~halts (TM_from_str "1RB---_0RC0RG_1LC1RD_1RB0LE_0LD0LF_1RF1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RC1LD_1LB0RE_0RD0RF_1LF1RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_0LE1LE_1LF1LE_1RB0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LF_0RE1RE_1RF1RE_1LB0RD_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_12 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RB_0RF0LF_1LC1LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RD_1RE0LB_0LF0RF_1RC1RG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_297_13 : ~halts (TM_from_str "1RB---_0RC1LB_0RD0LF_0RE0RB_1LE1LF_0LG0LB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_0LD0RF_0LE0LB_1RE1RF_0RG0RB_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_14 : ~halts (TM_from_str "1RB---_0RC1LC_0LD0RF_1LE1RA_1RD0LC_0LB0RG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0RD0LF_1RE1LA_1LD0RC_0RB0LG_0RE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_15 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_0RC1RF_1RG0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_0LC1LF_1LG0RD_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_16 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RD_1RE1RD_0RA0LF_0LE1LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LD_1LE1LD_0LA0RF_0RE1RG_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_17 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LG_1RE0RG_1LF1RF_1RA1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RG_1LE0LG_1RF1LF_1LA1RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_18 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RG_1LB1LF_0LD0LE_1LA1RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LG_1RB1RF_0RD0RE_1RA1LE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_19 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_1RE0LF_1RC1RD_0LD0LB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LG_1LE0RF_1LC1LD_0RD0RB_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_20 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RF_1RE0RG_1RF1RB_0LG0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LF_1LE0LG_1LF1LB_0RG0RF_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_21 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RD_1RF0RC_1LG0LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LD_1LF0LC_1RG0RF_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_22 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RE_1LE0LG_1RF0LD_1RC1RB_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LE_1RE0RG_1LF0RD_1LC1LB_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_297_23 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RE_0LE1LD_0LF1LD_1RF0RG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD0LE_0RE1RD_0RF1RD_1LF0LG_1LA0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_297_24 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0RD_0RE1RB_1LF0LG_1LG1LC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0LD_0LE1LB_1RF0RG_1RG1RC_1LF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
