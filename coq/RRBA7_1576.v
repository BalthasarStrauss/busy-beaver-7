(* RRBA7_1576.v — 1 machine-checked BB(7) RRBA proofs (shard 1576) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1576_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD---_0RE0LG_1LG0RF_0RD1LA_1LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
