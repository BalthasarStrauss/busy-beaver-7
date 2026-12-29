(* CTL7D_220.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 220) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0LG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0RG1RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0LG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0RG1RD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0RG1RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0LG1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0RG1RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_05 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_08 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_09 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_10 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_11 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_12 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_13 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_14 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_15 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_16 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_17 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_18 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_19 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_20 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_21 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_22 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_220_24 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LC1RE_0LF0RD_0RG1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RA1RD_1RC1LE_0RF0LD_0LG1RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
