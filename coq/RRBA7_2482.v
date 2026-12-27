(* RRBA7_2482.v — 1 machine-checked BB(7) RRBA proofs (shard 2482) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2482_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_1LE0RB_1LA1LD_1LG---_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
