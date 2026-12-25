(* RRBA7_1708.v — 1 machine-checked BB(7) RRBA proofs (shard 1708) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1708_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1RD_1LE0LG_1LF0RF_1LA0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
