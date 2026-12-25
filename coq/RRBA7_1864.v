(* RRBA7_1864.v — 1 machine-checked BB(7) RRBA proofs (shard 1864) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1864_00 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RC_0LB0RA_1LF1RE_---0LG_1LD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
