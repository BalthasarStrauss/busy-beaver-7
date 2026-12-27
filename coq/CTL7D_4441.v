(* CTL7D_4441.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4441_00 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0LB_1LB0LD_1RA0LG_0RF1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0RB_1RB0RD_1LA0RG_0LF1LD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4441_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RF_1LE0LA_0LF---_0RB0LB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LF_1RE0RA_0RF---_0LB0RB_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
