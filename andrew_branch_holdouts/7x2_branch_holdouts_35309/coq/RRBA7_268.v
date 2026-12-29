(* RRBA7_268.v — 1 machine-checked BB(7) RRBA proofs (shard 268) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_268_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_1LC0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.
