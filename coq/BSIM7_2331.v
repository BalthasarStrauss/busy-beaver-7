(* BSIM7_2331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414557272 ops=32458437 p=12 *)
Lemma bsim_2331_00 : halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1RE1LG_1RA1LE_1LD1RF_1LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458453). vm_cast_no_check (eq_refl (Some true)). Qed.
