(* RRBA7_1843.v — 1 machine-checked BB(7) RRBA proofs (shard 1843) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1843_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LG_1RA0LE_0RG1LF_0LD0LE_0LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
