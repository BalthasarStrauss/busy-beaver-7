(* RRBA7_3583.v — 1 machine-checked BB(7) RRBA proofs (shard 3583) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3583_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RB1LD_1RE0LF_1RA1RA_---1LC_0RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
