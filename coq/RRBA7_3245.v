(* RRBA7_3245.v — 1 machine-checked BB(7) RRBA proofs (shard 3245) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3245_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD---_1RE1LD_1RF0RA_---1RE_0RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
