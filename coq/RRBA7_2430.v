(* RRBA7_2430.v — 1 machine-checked BB(7) RRBA proofs (shard 2430) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2430_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RC0LD_0LE1RB_1LF1LE_0RB0RE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
