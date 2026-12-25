(* RRBA7_1583.v — 1 machine-checked BB(7) RRBA proofs (shard 1583) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1583_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_1LA0LD_1RF---_0RA0RG_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
