(* RRBA7_1914.v — 1 machine-checked BB(7) RRBA proofs (shard 1914) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1914_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_0LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
