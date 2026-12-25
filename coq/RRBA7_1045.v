(* RRBA7_1045.v — 1 machine-checked BB(7) RRBA proofs (shard 1045) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1045_00 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RC_1LA0RG_1LF1LF_0LA0LE_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
