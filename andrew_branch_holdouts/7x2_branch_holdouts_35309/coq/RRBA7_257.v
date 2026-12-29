(* RRBA7_257.v — 1 machine-checked BB(7) RRBA proofs (shard 257) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RE1 mir=False *)
Lemma rrba_257_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD1LC_1RE1RF_0RA0RB_1RG0LF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 6%nat 40000%N). vm_cast_no_check (eq_refl true). Qed.
