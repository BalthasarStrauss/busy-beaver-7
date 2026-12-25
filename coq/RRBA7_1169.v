(* RRBA7_1169.v — 1 machine-checked BB(7) RRBA proofs (shard 1169) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1169_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RA1LD_1LE0LG_1RF0LC_---0LB_0LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
