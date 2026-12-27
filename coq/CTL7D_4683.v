(* CTL7D_4683.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4683) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_0RE1RD_1LF1RA_1RB---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_0LE1LD_1RF1LA_1LB---_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_01 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RF_1RE0LB_0RD1RC_1LB0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LF_1LE0RB_0LD1LC_1RB0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_02 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RC_0RC1LE_1LF0LD_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1LC_0LC1RE_1RF0RD_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD1RB_0LE0RD_1LF0LD_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD1LB_0RE0LD_1RF0RD_0LB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_04 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LB---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RB---_0RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_05 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LE_0RG1LC_1LF0RD_1LD1RF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RE_0LG1RC_1RF0LD_1RD1LF_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4683_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD0LC_1RE---_1LF1LE_1RA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0LD0RC_1LE---_1RF1RE_1LA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
