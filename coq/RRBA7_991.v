(* RRBA7_991.v — 1 machine-checked BB(7) RRBA proofs (shard 991) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_991_00 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RG0LD_1RE1LF_1RA0LB_---0RE_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
