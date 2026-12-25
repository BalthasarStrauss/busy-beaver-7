(* RRBA7_1848.v — 1 machine-checked BB(7) RRBA proofs (shard 1848) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1848_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_1RC1LE_1LC0RB_0RA0LC_0RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
