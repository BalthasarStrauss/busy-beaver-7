(* CTL7D_040.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 40) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_01 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_15 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_16 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_19 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_21 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_22 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_23 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_24 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_0LA1LE_1LA1RE_1RG0RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LD1RC_0RA1RE_1RA1LE_1LG0LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
