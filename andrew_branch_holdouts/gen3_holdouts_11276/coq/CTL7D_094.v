(* CTL7D_094.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 94) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1LG1RA_0RB1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1RG1LA_0LB1RA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_094_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
