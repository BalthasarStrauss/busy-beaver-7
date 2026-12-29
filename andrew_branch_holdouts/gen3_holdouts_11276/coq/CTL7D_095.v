(* CTL7D_095.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 95) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_02 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_06 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_1RG1RA_0RB1LA_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_1LE1RD_1LG1LA_0LB1RA_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_095_22 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_23 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_095_24 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1LA_0LE1RD_1LF0LD_1RB0RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
