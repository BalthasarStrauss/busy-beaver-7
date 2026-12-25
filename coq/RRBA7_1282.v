(* RRBA7_1282.v — 1 machine-checked BB(7) RRBA proofs (shard 1282) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1282_00 : ~halts (TM_from_str "1RB1RE_1LC0LC_---1LD_0LE0RG_1LF0LB_1RA1RG_1LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
