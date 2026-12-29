(* CTL7D_299.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 299) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_19 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_299_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_1LG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_1RG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
