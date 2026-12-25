(* RRBA7_1452.v — 1 machine-checked BB(7) RRBA proofs (shard 1452) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1452_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RE0LD_0RE1LG_0RF---_1RA0RD_0LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
