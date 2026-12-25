(* RRBA7_2152.v — 1 machine-checked BB(7) RRBA proofs (shard 2152) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2152_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_1LG0LA_0LB1LF_1LF0RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
