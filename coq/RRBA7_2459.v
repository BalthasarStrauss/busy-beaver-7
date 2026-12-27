(* RRBA7_2459.v — 1 machine-checked BB(7) RRBA proofs (shard 2459) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2459_00 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LG1LD_1RB1LA_1LF0RB_1LD1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
