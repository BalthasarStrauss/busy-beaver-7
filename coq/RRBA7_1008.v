(* RRBA7_1008.v — 1 machine-checked BB(7) RRBA proofs (shard 1008) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1008_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_0LE0LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
