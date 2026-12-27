(* BSIM7_9773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179123792644 ops=42846815 p=6 *)
Lemma bsim_9773_00 : halts (TM_from_str "1RB0RC_1LA0RE_0LF1LD_1LB---_0LG0RF_1LG1RE_1RB1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42846831). vm_cast_no_check (eq_refl (Some true)). Qed.
