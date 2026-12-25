(* CTL7D_005.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RA1LD_1RE0LG_0LC1LE_---1RC_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_0LA1RD_1LE0RG_0RC1RE_---1LC_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_01 : ~halts (TM_from_str "1RB0LE_0LC1LD_1LA1LC_0RA1RD_0RG1LF_---1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RD_1RA1RC_0LA1LD_0LG1RF_---1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_005_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RA_1LE1RG_1LA0LE_---1RA_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LA_1RE1LG_1RA0RE_---1LA_0LE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_005_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_1LE1RD_0LF1LA_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 6 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RD1LD_0RA1LA_1LF0LG_1RC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LD1RD_0LA1RA_1RF0RG_1LC0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_05 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1RA_1RE0LF_1LD0RD_0LG---_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1LA_1LE0RF_1RD0LD_0RG---_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_1RE0RF_1LA0LF_0LC1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LG_1LE0LF_1RA0RF_0RC1RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG_cr mir=False *)
Lemma ctld_005_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RE_---1RE_0LF1LF_1RG1LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG_cr 0 30000 20000 4 24 (1%nat :: 2%nat :: 3%nat :: 4%nat :: nil) 2%nat 2%nat)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD NG mir=False *)
Lemma ctld_005_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RA_1LD0RE_1RC1LF_0LA1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_orig _ (NG 0 10000 10000 3 0 6 0 true)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_005_09 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
