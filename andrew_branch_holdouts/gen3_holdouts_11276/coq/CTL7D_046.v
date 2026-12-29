(* CTL7D_046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 46) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0LG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0RG0LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0LG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0RG0LE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0LG0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0RG0LE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0LG0RE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0RG0LE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_19 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_20 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_046_21 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_046_24 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD1LC_1LB1LE_1LA1RE_0RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD1RC_1RB1RE_1RA1LE_0LG0LE_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
