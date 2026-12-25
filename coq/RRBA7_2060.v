(* RRBA7_2060.v — 1 machine-checked BB(7) RRBA proofs (shard 2060) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2060_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1LE0LB_1LB0RA_---0RA_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
