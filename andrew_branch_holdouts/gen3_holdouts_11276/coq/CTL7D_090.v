(* CTL7D_090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 90) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0RG1LA_0RB1LA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0LG1RA_0LB1RA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_090_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_1RG1RA_0LB1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
