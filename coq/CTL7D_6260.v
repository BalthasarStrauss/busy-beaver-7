(* CTL7D_6260.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6260_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LG0LD_1RE1LF_0RA---_0LB0LC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RG0RD_1LE1RF_0LA---_0RB0RC_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6260_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LC1LE_1RA0LC_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LB0RD_0RC1RE_1LA0RC_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6260_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LF1LD_0LE0RE_0RA0RB_1LG0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RF1RD_0RE0LE_0LA0LB_1RG0RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6260_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD0LE_1LE1RF_0RE1LC_1RB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD0RE_1RE1LF_0LE1RC_1LB0LA_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
