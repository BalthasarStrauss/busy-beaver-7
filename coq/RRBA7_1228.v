(* RRBA7_1228.v — 1 machine-checked BB(7) RRBA proofs (shard 1228) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1228_00 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LD_1RC0RE_1LG1RF_0RE1RB_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
