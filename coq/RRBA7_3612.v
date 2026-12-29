(* RRBA7_3612.v — 1 machine-checked BB(7) RRBA proofs (shard 3612) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3612_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RE_0RF0RG_0RC1LD_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
