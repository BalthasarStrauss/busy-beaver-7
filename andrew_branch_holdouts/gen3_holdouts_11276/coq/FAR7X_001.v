(* FAR7X_001.v — 4 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 1) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_001_00 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RA---") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 20000 10000 4 3200 1 4 3 16 1)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_001_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE0LG_0LD---") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_001_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0LG_0LA---") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 20000 10000 6 3200 2 4 4 12 0)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_001_03 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RD---") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 20000 10000 4 3200 1 4 3 16 1)). vm_cast_no_check (eq_refl true). Qed.
