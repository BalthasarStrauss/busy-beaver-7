(* IND7_151.v — 2 machine-checked axiom-free BB(7) Inductive72 proofs (shard 151) *)
From BusyCoq Require Import IND7_Base.

(* IND7 default T=3000 *)
Lemma ind7_151_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD1LC_0LF0LE_1RG1LD_1LA---_0RG0RB") c0.
Proof. solve_ind7_vm 3000%N. Qed.

(* IND7 default T=3000 *)
Lemma ind7_151_01 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RC_1RG0LE_1LF1LE_1LD1RF_---0RA") c0.
Proof. solve_ind7_vm 3000%N. Qed.
