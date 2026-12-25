(* RRBA7_2068.v — 1 machine-checked BB(7) RRBA proofs (shard 2068) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2068_00 : ~halts (TM_from_str "1RB1RC_1LA0LG_1LD0RD_1LE0RA_1LF1LC_0LA1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
