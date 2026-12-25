(* RRBA7_2019.v — 1 machine-checked BB(7) RRBA proofs (shard 2019) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2019_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0LC_1LE0LB_1LF0RA_0RB1LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
