(* RRBA7_1170.v — 1 machine-checked BB(7) RRBA proofs (shard 1170) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1170_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_1LE1LC_1RF0LG_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
