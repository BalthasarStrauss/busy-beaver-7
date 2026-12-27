(* RRBA7_3032.v — 1 machine-checked BB(7) RRBA proofs (shard 3032) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3032_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_1LD1RG_0RA0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
