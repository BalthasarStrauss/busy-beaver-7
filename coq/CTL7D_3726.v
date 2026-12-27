(* CTL7D_3726.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3726) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3726_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
