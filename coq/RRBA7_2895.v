(* RRBA7_2895.v — 1 machine-checked BB(7) RRBA proofs (shard 2895) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2895_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE1LG_1LF1RG_1LA1LD_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
