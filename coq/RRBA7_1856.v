(* RRBA7_1856.v — 1 machine-checked BB(7) RRBA proofs (shard 1856) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1856_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LA_1LA0RF_1RB0RG_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
