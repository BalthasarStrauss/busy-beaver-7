(* RRBA7_1607.v — 1 machine-checked BB(7) RRBA proofs (shard 1607) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1607_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RE_0RD0LA_1RC0RF_0RG0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
