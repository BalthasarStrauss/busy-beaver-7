(* RRBA7_1070.v — 1 machine-checked BB(7) RRBA proofs (shard 1070) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1070_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_0LE1LC_1LA1RF_0RC---_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
