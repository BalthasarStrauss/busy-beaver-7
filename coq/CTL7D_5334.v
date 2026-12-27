(* CTL7D_5334.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5334) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5334_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LD_1RE1LC_0RF0RA_---1RC_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RD_1LE1RC_0LF0LA_---1LC_1RG1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
