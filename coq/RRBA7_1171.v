(* RRBA7_1171.v — 1 machine-checked BB(7) RRBA proofs (shard 1171) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1171_00 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RA_1LE0RB_0LG1RF_---0RD_1LB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
