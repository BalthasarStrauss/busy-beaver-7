(* FAR7X_004.v — 1 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 4) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=True *)
Lemma far7x_004_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE0RG_0RB---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RD_0LD0LF_0LE0LG_0LB---") (RNGS_mod_FAR 30000 15000 12 3200 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
