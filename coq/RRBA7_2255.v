(* RRBA7_2255.v — 1 machine-checked BB(7) RRBA proofs (shard 2255) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2255_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0LF_1LB0RA_---1RC_1LD1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
