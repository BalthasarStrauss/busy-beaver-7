(* CTL7D_298.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 298) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0LG1RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0RG1LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_19 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_298_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RD1LC_0RF0LE_1RA1LD_0RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LD1RC_0LF0RE_1LA1RD_0LG1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
