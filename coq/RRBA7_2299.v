(* RRBA7_2299.v — 1 machine-checked BB(7) RRBA proofs (shard 2299) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2299_00 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LF_1LA0LE_1RC1LD_1LG1LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
