(* RRBA7_1990.v — 1 machine-checked BB(7) RRBA proofs (shard 1990) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1990_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0LF0LE_0LD0RE_1RA0RC_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
