(* FAR7X_007.v — 2 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 7) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_007_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LA1RG_1LE1LD_1LF1LC_1LB1RF_---1RA") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 40000 20000 3 3200 2 2 4 16 2)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RNGS_mod_FAR mir=False *)
Lemma far7x_007_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0RA_1LE0RC_---0LF_0LA1RF_0RD1RF") c0.
Proof. apply (prove_far7x_orig _ (RNGS_mod_FAR 80000 35000 3 3200 1 4 3 16 1)). vm_cast_no_check (eq_refl true). Qed.
