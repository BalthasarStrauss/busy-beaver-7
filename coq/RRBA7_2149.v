(* RRBA7_2149.v — 1 machine-checked BB(7) RRBA proofs (shard 2149) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2149_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LC0LD_1LG1LE_0LF1LE_0RD1LD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
