(* RRBA7_1289.v — 1 machine-checked BB(7) RRBA proofs (shard 1289) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1289_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_0LD0RG_0LA1LE_1RC1LA_0LE1LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
