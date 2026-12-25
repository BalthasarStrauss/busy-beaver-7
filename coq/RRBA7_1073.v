(* RRBA7_1073.v — 1 machine-checked BB(7) RRBA proofs (shard 1073) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1073_00 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_1LG0RC_1LF1LA_0RD0LG_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
