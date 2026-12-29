(* FAR7X_003.v — 3 machine-checked BB(7) FAR7X extended pushdown-stack FAR proofs (shard 3) *)
From BusyCoq Require Import FAR7X_Base.

(* FAR7X RWL_mod_BQSym_FAR mir=False *)
Lemma far7x_003_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RD---") c0.
Proof. apply (prove_far7x_orig _ (RWL_mod_BQSym_FAR 20000 10000 2 3200 1 0 0 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RWL_mod_BQSym_FAR mir=False *)
Lemma far7x_003_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RD---") c0.
Proof. apply (prove_far7x_orig _ (RWL_mod_BQSym_FAR 20000 10000 2 3200 1 0 0 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* FAR7X RWL_mod_BQSym_FAR mir=False *)
Lemma far7x_003_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RD---") c0.
Proof. apply (prove_far7x_orig _ (RWL_mod_BQSym_FAR 20000 10000 2 3200 1 0 0 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.
