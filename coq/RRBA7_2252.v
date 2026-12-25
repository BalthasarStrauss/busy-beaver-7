(* RRBA7_2252.v — 1 machine-checked BB(7) RRBA proofs (shard 2252) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2252_00 : ~halts (TM_from_str "1RB1RD_1LC1LC_1LD1RA_1RC0LE_---1LF_0RG0RB_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
