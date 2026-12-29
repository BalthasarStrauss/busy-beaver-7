(* CTL7D_050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 50) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_00 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0LG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0RG1LD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_02 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_03 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_05 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_06 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_07 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_08 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_09 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_11 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_12 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_13 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_14 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_15 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_16 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_17 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_18 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_19 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_20 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_21 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_22 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_23 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_050_24 : ~halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_1RE1LA_1RF0RC_0RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1LB1RC_1LE1RA_1LF0LC_0LG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
