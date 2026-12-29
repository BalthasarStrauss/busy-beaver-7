(* BSIM7_7383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25785572484 ops=302174746 p=12 *)
Lemma bsim_7383_00 : halts (TM_from_str "1RB1RF_1RC0RF_1LD1RE_0RC0LD_1LA0RA_1LG1RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 302174762). vm_cast_no_check (eq_refl (Some true)). Qed.
