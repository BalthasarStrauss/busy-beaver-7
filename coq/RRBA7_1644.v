(* RRBA7_1644.v — 1 machine-checked BB(7) RRBA proofs (shard 1644) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1644_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LC1RE_1LG1LF_1LF0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
