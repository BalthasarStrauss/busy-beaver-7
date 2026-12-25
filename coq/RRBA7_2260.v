(* RRBA7_2260.v — 1 machine-checked BB(7) RRBA proofs (shard 2260) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2260_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE1LD_0RE---_1LF0RA_0LA0LB_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
