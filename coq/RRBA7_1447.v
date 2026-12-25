(* RRBA7_1447.v — 1 machine-checked BB(7) RRBA proofs (shard 1447) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1447_00 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LD1LB_0LE0LF_0RF1LG_1RA0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
