(* RRBA7_2193.v — 1 machine-checked BB(7) RRBA proofs (shard 2193) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2193_00 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LF1RD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
