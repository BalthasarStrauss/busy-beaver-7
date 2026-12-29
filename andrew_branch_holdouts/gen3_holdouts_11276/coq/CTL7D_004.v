(* CTL7D_004.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1LG_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1RG_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RA_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LA_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RA_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LA_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RB_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LB_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RB_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LB_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RC_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LC_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RC_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LC_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RD_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LD_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RD_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LD_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RE_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LE_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RE_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LE_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RF_0RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LF_0LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LG0RC_1LF1RF_1RE0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RG0LC_1RF1LF_1LE0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_004_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LF0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RF0LB_0LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
