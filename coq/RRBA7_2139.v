(* RRBA7_2139.v — 1 machine-checked BB(7) RRBA proofs (shard 2139) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2139_00 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0LF_1RA1LE_1LG0LD_1RG1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
