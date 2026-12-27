(* RRBA7_3020.v — 1 machine-checked BB(7) RRBA proofs (shard 3020) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3020_00 : ~halts (TM_from_str "1RB---_1LC1RC_1LE0RD_0LG1RC_1LF1LC_1RE1LA_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
