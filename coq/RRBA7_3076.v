(* RRBA7_3076.v — 1 machine-checked BB(7) RRBA proofs (shard 3076) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3076_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LF_0LD0LB_0LG---_0LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
