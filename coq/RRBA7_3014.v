(* RRBA7_3014.v — 1 machine-checked BB(7) RRBA proofs (shard 3014) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3014_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1LE0RC_1LA1LF_1LD1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
