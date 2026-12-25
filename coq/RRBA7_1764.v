(* RRBA7_1764.v — 1 machine-checked BB(7) RRBA proofs (shard 1764) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1764_00 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LE_0RA0LF_1LF1RF_1LC1LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
