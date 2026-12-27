(* RRBA7_2456.v — 1 machine-checked BB(7) RRBA proofs (shard 2456) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2456_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RE_1RF1LE_0RC0RG_1RB1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
