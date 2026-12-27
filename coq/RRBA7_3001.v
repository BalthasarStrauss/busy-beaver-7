(* RRBA7_3001.v — 1 machine-checked BB(7) RRBA proofs (shard 3001) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3001_00 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD1LF_1LB0RA_1LC1LG_1LG---_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
