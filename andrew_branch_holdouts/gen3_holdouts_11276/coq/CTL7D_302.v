(* CTL7D_302.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 302) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0LG1RE_1RA1LF_0RD0LE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0RG1LE_1LA1RF_0LD0RE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_15 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_16 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_19 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_23 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_302_24 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LC_0RG1RE_1RA1LF_0RD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RC_0LG1LE_1LA1RF_0LD0RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
