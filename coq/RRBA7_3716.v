(* RRBA7_3716.v — 1 machine-checked BB(7) RRBA proofs (shard 3716) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3716_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LE1LD_1RA0LB_0RA1RD_---0LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
