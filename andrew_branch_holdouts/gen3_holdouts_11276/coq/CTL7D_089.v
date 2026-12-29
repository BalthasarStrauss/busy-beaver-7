(* CTL7D_089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 89) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_089_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
