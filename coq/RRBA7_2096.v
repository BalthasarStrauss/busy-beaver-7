(* RRBA7_2096.v — 1 machine-checked BB(7) RRBA proofs (shard 2096) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2096_00 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LE0LA_1LA1LG_0LA0RF_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
