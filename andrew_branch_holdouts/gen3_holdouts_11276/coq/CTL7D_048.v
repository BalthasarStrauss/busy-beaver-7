(* CTL7D_048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 48) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1LG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1RG0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1LG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1RG0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1LG0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1RG0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_19 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_20 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_21 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_24 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_1LG0LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
