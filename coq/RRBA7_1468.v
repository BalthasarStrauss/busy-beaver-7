(* RRBA7_1468.v — 1 machine-checked BB(7) RRBA proofs (shard 1468) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1468_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0LE_1LE0RA_1LA1LF_1LG1LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
