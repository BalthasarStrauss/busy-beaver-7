(* RRBA7_3220.v — 1 machine-checked BB(7) RRBA proofs (shard 3220) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3220_00 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LE0LD_1RE---_1LF0RA_1LD1LC_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
