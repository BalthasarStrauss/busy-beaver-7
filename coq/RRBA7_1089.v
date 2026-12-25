(* RRBA7_1089.v — 1 machine-checked BB(7) RRBA proofs (shard 1089) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1089_00 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF1LD_1LA1LE_1LD0RB_---0LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
