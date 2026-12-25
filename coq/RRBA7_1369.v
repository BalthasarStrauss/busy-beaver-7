(* RRBA7_1369.v — 1 machine-checked BB(7) RRBA proofs (shard 1369) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1369_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_0LB---_1LB0RF_0RG0RB_1LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
