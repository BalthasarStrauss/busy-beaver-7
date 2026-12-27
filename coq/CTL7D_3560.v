(* CTL7D_3560.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3560) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE1LF_1RB0RB_1LB0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE1RF_1LB0LB_1RB0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RG1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_02 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF0RD_1LA1LD_1RA0RC_0LD---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LF0LD_1RA1RD_1LA0LC_0RD---_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RB0LD_0RE0LC_1LB0RA_1RD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LB0RD_0LE0RC_1RB0LA_1LD0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RF0RE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LF0LE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0LF_1RE0LD_0LB0RC_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0RF_1LE0RD_0RB0LC_0LG1RC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3560_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_0RA0LE_0LF1LE_1LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RD_0LA0RE_0RF1RE_1RD0RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_07 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD0LD_1LE1RA_1RF1LB_0LE1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0LD0RD_1RE1LA_1LF1RB_0RE1RF_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_08 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RC_0LF1LE_1LA0LA_0RB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LC_0RF1RE_1RA0RA_0LB0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3560_09 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
