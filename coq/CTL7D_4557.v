(* CTL7D_4557.v — 4 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4557_00 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_1LE1LB_1RC0RB_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_1RE1RB_1LC0LB_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4557_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LC1LD_1LE0LD_0LF---_1RG0LF_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_0RC1RD_1RE0RD_0RF---_1LG0RF_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4557_02 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD1RC_1LE0LB_---1LB_0LA0LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD1LC_1RE0RB_---1RB_0RA0RD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4557_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0RC_1LE0RA_0RC0LB_1LE0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0LC_1RE0LA_0LC0RB_1RE0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
