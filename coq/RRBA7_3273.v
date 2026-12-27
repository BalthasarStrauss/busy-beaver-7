(* RRBA7_3273.v — 1 machine-checked BB(7) RRBA proofs (shard 3273) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3273_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RD_1LF1RE_---0RB_0RD1LG_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
