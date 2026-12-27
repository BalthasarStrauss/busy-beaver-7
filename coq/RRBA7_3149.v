(* RRBA7_3149.v — 1 machine-checked BB(7) RRBA proofs (shard 3149) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3149_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_---1LA_0LA0RE_1RA1RD_1LG0LG_1RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
