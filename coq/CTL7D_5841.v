(* CTL7D_5841.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5841_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LF0LD_0RA0LB_0LC0RE_0RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RF0RD_0LA0RB_0RC0LE_0LA1LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5841_01 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD0LB_1LG0RE_1RF1LE_---1RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD0RB_1RG0LE_1LF1RE_---1LD_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5841_02 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RD0LB_1RE1RD_1LC0RF_1LG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LD0RB_1LE1LD_1RC0LF_1RG---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5841_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LC0RB_1LE1RA_0RF0LE_0LG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RC0LB_1RE1LA_0LF0RE_0RG0LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
