(* BSIM7_8794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138856818621412 ops=40532081 p=10 *)
Lemma bsim_8794_00 : halts (TM_from_str "1RB0LD_0RC0LE_1RD1RF_1LA0LD_0RA1RF_1RG---_0RB1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40532097). vm_cast_no_check (eq_refl (Some true)). Qed.
