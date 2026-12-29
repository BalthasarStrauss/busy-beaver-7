(* FAR7X_002.v — 1 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 2) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_BQSym_FAR mir=True *)
Lemma far7x_002_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_far7x_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1RC0RD_0LD0LF_0LE0LG_1RA---") (RNGS_mod_BQSym_FAR 20000 10000 6 3200 1 0 0 2 2 3 12 0)). check_mirror_id7_farx. vm_cast_no_check (eq_refl true). Qed.
