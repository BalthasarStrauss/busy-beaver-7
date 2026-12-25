(* RRBA7_992.v — 1 machine-checked BB(7) RRBA proofs (shard 992) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_992_00 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RG0LD_1RE0LF_1RA0LF_---1LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
