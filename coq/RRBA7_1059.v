(* RRBA7_1059.v — 1 machine-checked BB(7) RRBA proofs (shard 1059) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1059_00 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LA0RC_1LE0LC_1RC1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
