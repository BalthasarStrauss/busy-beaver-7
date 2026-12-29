(* CTL7D_310.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 310) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_00 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_01 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_02 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_03 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_04 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_07 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_08 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_09 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_10 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_11 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD0LG_1RE1RD_1LA0RD_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_12 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_13 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_14 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_15 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_16 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_17 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_18 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_19 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_20 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_21 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_22 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_23 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_310_24 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
