(* RRBA7_3403.v — 1 machine-checked BB(7) RRBA proofs (shard 3403) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3403_00 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB1RA_1RF1LB_1RG0RC_0RA0LF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
