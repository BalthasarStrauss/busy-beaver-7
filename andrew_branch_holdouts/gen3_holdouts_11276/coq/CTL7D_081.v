(* CTL7D_081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 81) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RB1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LB1RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RB1LC_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LB1RC_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_081_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_081_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0LG0RE_1LA1RE_1RF1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0RG0LE_1RA1LE_1LF1RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
