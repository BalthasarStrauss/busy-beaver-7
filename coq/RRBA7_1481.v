(* RRBA7_1481.v — 1 machine-checked BB(7) RRBA proofs (shard 1481) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1481_00 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD---_1LA0RA_1RF1LG_1LE1RG_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
