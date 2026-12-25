(* RRBA7_1998.v — 1 machine-checked BB(7) RRBA proofs (shard 1998) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1998_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_0LE1RG_1RF0RE_1LB---_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
