(* CTL7D_6352.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6352) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6352_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RA_0LE---_0LG1LF_1LG0LA_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD1LA_0RE---_0RG1RF_1RG0RA_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
