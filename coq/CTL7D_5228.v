(* CTL7D_5228.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5228) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0RC1RD_0LF0LE_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0LC1LD_0RF0RE_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LE0LD_0RA1LB_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RE0RD_0LA1RB_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_02 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD1LC_1LE0LB_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD1RC_1RE0RB_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_03 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_1LD1RF_---0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_1RD1LF_---0LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RD_0LE0RC_0RA0LC_0RE---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LD_0RE0LC_0LA0RC_0LE---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_05 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD1RA_1RE0LE_1LF0LA_1LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1LD1LA_1LE0RE_1RF0RA_1RD0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5228_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RA_1LE1LF_0LB1RD_0LA1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD0LA_1RE1RF_0RB1LD_0RA1RB_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RF_1LE1LC_1RG1LD_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD1LF_1RE1RC_1LG1RD_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5228_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_1RD1RB_1LE0RA_1LF0LE_1RD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1LD1LB_1RE0LA_1RF0RE_1LD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
