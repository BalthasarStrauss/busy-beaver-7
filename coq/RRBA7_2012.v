(* RRBA7_2012.v — 1 machine-checked BB(7) RRBA proofs (shard 2012) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2012_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_1RE0RA_0LF0LC_1LA0RF_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
