(* CTL7D_201.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 201) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0RG_1RA0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_201_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_201_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_201_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_201_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_201_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_201_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LB_0RF0RE_1RD0LG_1RA0LE_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
