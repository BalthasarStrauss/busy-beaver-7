(* RRBA7_1950.v — 1 machine-checked BB(7) RRBA proofs (shard 1950) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1950_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_0RF1LF_0LC1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
