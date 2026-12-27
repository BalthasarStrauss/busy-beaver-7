(* RRBA7_2431.v — 1 machine-checked BB(7) RRBA proofs (shard 2431) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2431_00 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1LD_0RF0RE_1RF0LG_1RG0RA_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
