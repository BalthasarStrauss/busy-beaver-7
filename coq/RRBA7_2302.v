(* RRBA7_2302.v — 1 machine-checked BB(7) RRBA proofs (shard 2302) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2302_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RG_1RG0LE_---1LF_1LC0LF_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
