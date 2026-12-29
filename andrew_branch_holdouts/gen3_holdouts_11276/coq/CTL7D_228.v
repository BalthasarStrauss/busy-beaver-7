(* CTL7D_228.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 228) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0RG0RB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0LG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0RG0RB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0LG0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0RG0RB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0LG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0RG0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_17 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_20 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_21 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_22 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_23 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_24 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LF0LD_0RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RB_0LB0LC_0RF0RD_0LG0RB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
