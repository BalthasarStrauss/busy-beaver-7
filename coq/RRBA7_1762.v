(* RRBA7_1762.v — 1 machine-checked BB(7) RRBA proofs (shard 1762) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1762_00 : ~halts (TM_from_str "1RB0RE_0LC0RE_1LA1LD_1LB---_0RA1LF_0LG---_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
