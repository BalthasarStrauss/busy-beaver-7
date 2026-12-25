(* RRBA7_1502.v — 1 machine-checked BB(7) RRBA proofs (shard 1502) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1502_00 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD0RG_1LE1RB_1RC1LA_1LC0RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
