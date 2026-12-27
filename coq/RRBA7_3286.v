(* RRBA7_3286.v — 1 machine-checked BB(7) RRBA proofs (shard 3286) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3286_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_1RG0RF_0LE1LA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
