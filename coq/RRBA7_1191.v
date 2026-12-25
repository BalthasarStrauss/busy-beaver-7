(* RRBA7_1191.v — 1 machine-checked BB(7) RRBA proofs (shard 1191) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1191_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD1LC_1RE0LC_0RF---_0RA1RG_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
