(* CTL7D_111.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 111) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1LG0LF_1RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1RG0RF_1LA1RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_11 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_14 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_15 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_16 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_17 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_18 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_19 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_20 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_21 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_22 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_23 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_111_24 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
