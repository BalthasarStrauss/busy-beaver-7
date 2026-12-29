(* CTL7D_187.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 187) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_00 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE0LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_01 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_02 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_04 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_05 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_06 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_08 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_10 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_14 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_15 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_16 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_17 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_18 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_19 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_20 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_21 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_22 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_23 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_187_24 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LE_0RA0RD_1RB0LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
