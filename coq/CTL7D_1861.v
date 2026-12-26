(* CTL7D_1861.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1861) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_00 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LC0LD_0RF1RA_1RG0LC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RC0RD_0LF1LA_1LG0RC_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_01 : ~halts (TM_from_str "1RB---_1LC0LD_1LD0RB_1RE0LG_1RF0RD_1RC0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD0LB_1LE0RG_1LF0LD_1LC0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LA_0RF1LB_0RG0RC_0LB0RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1RA_0LF1RB_0LG0LC_0RB0LG_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_03 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0LD_1LE0LC_1RC0LB_1RG1RE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LF0RD_1RE0RC_1LC0RB_1LG1LE_0RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC0LC_0RA1RF_1RG0RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RC0RC_0LA1LF_1LG0LA_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RA0LD_0RE0LE_0LF0LC_1RD0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LA0RD_0LE0RE_0RF0RC_1LD0RG_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_06 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0LC_0LE0LC_0LF0RB_1RG0RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0RD0RC_0RE0RC_0RF0LB_1LG0LD_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_07 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LD_1LE1LB_1LF0LA_1RG0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1RD_1RE1RB_1RF0RA_1LG0RE_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_08 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1LF_0RB---_1LB0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LF0RD_1RE1RF_0LB---_1RB0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RC0LD_1LE0RA_1LF0LA_0LG0RG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LC0RD_1RE0LA_1RF0RA_0RG0LG_1RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LE1LB_1RF0LB_1RG0RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE0RD_1RE1RB_1LF0RB_1LG0LA_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB0LG_0RA1RF_1LG0RD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB0RG_0LA1LF_1RG0LD_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB0LG_0RA1RF_1LG0RD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB0RG_0LA1LF_1RG0LD_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RE1LD_0LE0LF_0RA0LG_1RC0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LE1RD_0RE0RF_0LA0RG_1LC0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_15 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_17 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LD_1RE1LD_1RF1LG_1RA0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD0RD_1LE1RD_1LF1RG_1LA0LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_18 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0LC0LB_1RF0LE_0RA---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_0RC0RB_1LF0RE_0LA---_1LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_19 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RA0RC_0LF0LE_1RF0LG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1LD_0LA0LC_0RF0RE_1LF0RG_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE1RA_0LF1LE_1LC0LF_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_1RE1LA_0RF1RE_1RC0RF_0RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_21 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0LB_1RE0LB_1RA0RF_1RG0RD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RD0RB_1LE0RB_1LA0LF_1LG0LD_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LA1LD_0LE1LE_1RF0LC_0RG0RD_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RA1RD_0RE1RE_1LF0RC_0LG0LD_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_23 : ~halts (TM_from_str "1RB---_1LC1RD_0LA1RB_1LE0RD_1RG0LF_0LE0LB_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RA1LB_1RE0LD_1LG0RF_0RE0RB_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1861_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1LB0RF_1RA1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1RB0LF_1LA1LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
