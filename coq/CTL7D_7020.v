(* CTL7D_7020.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7020_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RD0LB_1LE1RA_0RF0LA_1RB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LD0RB_1RE1LA_0LF0RA_1LB0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
