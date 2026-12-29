(* RRBA7_3742.v — 1 machine-checked BB(7) RRBA proofs (shard 3742) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3742_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RB_0RE1RB_1LD1RC_0LG0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
