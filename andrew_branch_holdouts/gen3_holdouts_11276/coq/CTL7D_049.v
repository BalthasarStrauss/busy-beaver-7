(* CTL7D_049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 49) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_05 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_06 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_07 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_08 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_09 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_11 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_12 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_13 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_14 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_15 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_16 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_17 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_18 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_19 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_20 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_21 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_22 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_23 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_049_24 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
