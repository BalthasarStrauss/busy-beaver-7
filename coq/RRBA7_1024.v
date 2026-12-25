(* RRBA7_1024.v — 1 machine-checked BB(7) RRBA proofs (shard 1024) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1024_00 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0LD_1RC0RE_1RG1LA_---0LC_0LA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
