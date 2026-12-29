(* CTL7D_6531.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6531) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_00 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RD_0LE0RC_1RA0LD_1RB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1LD_0RE0LC_1LA0RD_1LB1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE1LD_0LC1LD_0LA1RE_1LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE1RD_0RC1RD_0RA1LE_1RG---_0LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RB_1LB1LE_0RA0RB_1RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LB_1RB1RE_0LA0LB_1LG---_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_03 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_1RB0LD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_1LB0RD_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_04 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD1RA_1LE1LD_1RC0LF_0LD1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_0RD1LA_1RE1RD_1LC0RF_0RD1RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RD_0LE0RC_1RF0LD_0LF1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LD_0RE0LC_1LF0RD_0RF1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6531_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LF0LD_1LE0RB_0LC1LB_1RA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RF0RD_1RE0LB_0RC1RB_1LA1LE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6531_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1LB_0LE1RD_1RC0LB_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1RB_0RE1LD_1LC0RB_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
