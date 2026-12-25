(* RRBA7_2024.v — 1 machine-checked BB(7) RRBA proofs (shard 2024) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2024_00 : ~halts (TM_from_str "1RB1RA_0LB1LC_1LD1RG_0RE0LE_0LG0LF_1RG---_0RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
