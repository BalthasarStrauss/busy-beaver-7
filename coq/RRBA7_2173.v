(* RRBA7_2173.v — 1 machine-checked BB(7) RRBA proofs (shard 2173) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2173_00 : ~halts (TM_from_str "1RB1RB_0RC1RG_0RD1LF_1RE---_0LC0RA_1LE1LG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
