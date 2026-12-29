(* CTL7D_311.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 311) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_00 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_01 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_02 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_03 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_04 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1RG_1RE1RD_1LA0RD_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_07 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_311_08 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_09 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_10 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_11 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_12 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_13 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_14 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_15 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_16 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_17 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_18 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_19 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_20 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_21 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_22 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_23 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_311_24 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD1LG_1RE1RD_1LA0RD_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
