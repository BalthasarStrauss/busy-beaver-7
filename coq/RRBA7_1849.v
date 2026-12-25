(* RRBA7_1849.v — 1 machine-checked BB(7) RRBA proofs (shard 1849) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1849_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LA1RE_0RF1RA_0RB---_1LB1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
