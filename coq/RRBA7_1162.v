(* RRBA7_1162.v — 1 machine-checked BB(7) RRBA proofs (shard 1162) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1162_00 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LF_1RE0RA_1LC0LC_1LC0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
