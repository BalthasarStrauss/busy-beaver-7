(* RRBA7_2049.v — 1 machine-checked BB(7) RRBA proofs (shard 2049) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2049_00 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE0RD_1LB1RD_0LA0LF_0RC0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
