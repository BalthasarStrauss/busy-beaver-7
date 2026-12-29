(* CTL7D_301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1RG1RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1LG1LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_16 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_19 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_23 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_301_24 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
