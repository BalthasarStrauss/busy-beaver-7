(* RRBA7_1840.v — 1 machine-checked BB(7) RRBA proofs (shard 1840) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1840_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LC_1RB0LC_1LF---_0RA0RG_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
