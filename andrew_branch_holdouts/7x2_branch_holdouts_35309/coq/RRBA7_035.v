(* RRBA7_035.v — 1 machine-checked BB(7) RRBA proofs (shard 35) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_035_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LA1RG_1LE1LD_1LF0LA_1LB1RF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
