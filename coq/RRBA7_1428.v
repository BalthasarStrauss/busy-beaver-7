(* RRBA7_1428.v — 1 machine-checked BB(7) RRBA proofs (shard 1428) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1428_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RB_0LA1RE_1LA---_1LG1LB_0RC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
