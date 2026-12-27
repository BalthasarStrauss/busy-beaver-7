(* RRBA7_2486.v — 1 machine-checked BB(7) RRBA proofs (shard 2486) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2486_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RB1LD_1RE0LG_1LF1RA_0RF1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
