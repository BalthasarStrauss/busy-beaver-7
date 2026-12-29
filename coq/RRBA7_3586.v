(* RRBA7_3586.v — 1 machine-checked BB(7) RRBA proofs (shard 3586) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3586_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LC1RB_1LE1RA_1RG0LF_0LG1LE_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
