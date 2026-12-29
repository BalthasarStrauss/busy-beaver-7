(* CTL7D_271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_02 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_03 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_04 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_06 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_12 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_15 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_16 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_17 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_18 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_19 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_20 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_21 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0LG1RD_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0RG1LD_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_22 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0LG1LD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_23 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0RG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0LG1LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_24 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LC_1RA1LE_0RF0LD_0RG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RC_1LA1RE_0LF0RD_0LG1LD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
