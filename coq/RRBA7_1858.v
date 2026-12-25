(* RRBA7_1858.v — 1 machine-checked BB(7) RRBA proofs (shard 1858) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1858_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RC_1LG1RE_1LA0LC_1LE0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
