(* RRBA7_1527.v — 1 machine-checked BB(7) RRBA proofs (shard 1527) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1527_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD1LG_1LA1LF_0RD---_1RG0LD_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
