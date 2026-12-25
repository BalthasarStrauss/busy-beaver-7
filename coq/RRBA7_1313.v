(* RRBA7_1313.v — 1 machine-checked BB(7) RRBA proofs (shard 1313) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1313_00 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD1LC_0LB0RA_1LF1LG_---1LE_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
