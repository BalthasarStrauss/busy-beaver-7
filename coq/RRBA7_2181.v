(* RRBA7_2181.v — 1 machine-checked BB(7) RRBA proofs (shard 2181) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2181_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA0RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
