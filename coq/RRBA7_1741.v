(* RRBA7_1741.v — 1 machine-checked BB(7) RRBA proofs (shard 1741) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1741_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1LC_1RA1RE_1LF0RA_1RD0LF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
