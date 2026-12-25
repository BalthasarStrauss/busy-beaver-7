(* RRBA7_1626.v — 1 machine-checked BB(7) RRBA proofs (shard 1626) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1626_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA1LD_1LE1LF_1LA---_1RG0LC_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
