(* RRBA7_2036.v — 1 machine-checked BB(7) RRBA proofs (shard 2036) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2036_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RD_0LA0RD_1LF1LG_1LA0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
