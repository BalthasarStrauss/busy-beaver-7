(* RRBA7_1441.v — 1 machine-checked BB(7) RRBA proofs (shard 1441) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1441_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LB_1RE0RD_1LA0RA_1LE---_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
