(* BSIM7_16746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790654006589 ops=22525587 p=12 *)
Lemma bsim_16746_00 : halts (TM_from_str "1RB0LC_0RC0RF_1LD---_1LE1LD_0LG1LA_1LC0RF_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525603). vm_cast_no_check (eq_refl (Some true)). Qed.
