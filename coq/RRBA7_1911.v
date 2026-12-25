(* RRBA7_1911.v — 1 machine-checked BB(7) RRBA proofs (shard 1911) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1911_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_1LE0LC_0RE1LA_1RE1LG_0RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
