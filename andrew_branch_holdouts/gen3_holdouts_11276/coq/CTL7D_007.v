(* CTL7D_007.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_03 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_11 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RF0RB_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LF0LB_1LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_12 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_15 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_18 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_007_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LF0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_007_24 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RG0RB_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LG0LB_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
