(* RRBA7_1789.v — 1 machine-checked BB(7) RRBA proofs (shard 1789) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1789_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1LD_1LE0LE_0RB1LA_1RD1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
