(* RRBA7_1230.v — 1 machine-checked BB(7) RRBA proofs (shard 1230) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1230_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RE0LD_1RC0LD_1LA1RE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
