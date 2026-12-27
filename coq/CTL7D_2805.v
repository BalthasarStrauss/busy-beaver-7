(* CTL7D_2805.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2805) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_0RB0LE_0LF0RB_1LC1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_0LB0RE_0RF0LB_1RC1LC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD0RC_1RE0RA_1LF0LE_1RD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1LD0LC_1LE0LA_1RF0RE_1LD0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD1RB_1LE1LF_1LB0RF_1RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_0LD1LB_1RE1RF_1RB0LF_1LA0RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2805_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1LB0LE_0LA0LD_1RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_1RB0RE_0RA0RD_1LC0RA_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2805_04 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0LE_0LB0RA_0LA0LF_0RE1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0RE_0RB0LA_0RA0RF_0LE1RC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_05 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_0LE0LD_1RF1LC_1RF0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_0RE0RD_1LF1RC_1LF0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_06 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RC_1LF0LE_1RB1LB_1RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LC_1RF0RE_1LB1RB_1LA0RE_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2805_07 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LC_0LF0LE_1LD0LE_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RC_0RF0RE_1RD0RE_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
