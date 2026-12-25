(* RRBA7_1484.v — 1 machine-checked BB(7) RRBA proofs (shard 1484) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1484_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LG_0LF---_1RG0RC_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
