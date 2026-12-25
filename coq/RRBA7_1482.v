(* RRBA7_1482.v — 1 machine-checked BB(7) RRBA proofs (shard 1482) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1482_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1LF_1LC---_0LG0LB_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
