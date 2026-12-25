(* RRBA7_1712.v — 1 machine-checked BB(7) RRBA proofs (shard 1712) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1712_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1RF1RB_0RF1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
