(* RRBA7_1198.v — 1 machine-checked BB(7) RRBA proofs (shard 1198) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1198_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE0RG_1LF0RB_1LA1LD_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
