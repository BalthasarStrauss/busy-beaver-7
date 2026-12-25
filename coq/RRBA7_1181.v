(* RRBA7_1181.v — 1 machine-checked BB(7) RRBA proofs (shard 1181) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1181_00 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1RD_1RB0LE_1LF0RD_1LG1LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
