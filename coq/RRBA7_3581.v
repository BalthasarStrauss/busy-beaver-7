(* RRBA7_3581.v — 1 machine-checked BB(7) RRBA proofs (shard 3581) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3581_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD1RG_1RE1LG_1LF0LA_---1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
