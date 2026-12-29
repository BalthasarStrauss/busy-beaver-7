(* CTL7D_202.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 202) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1RG_1RA0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_202_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_202_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1RG_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD1LG_1RA0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
