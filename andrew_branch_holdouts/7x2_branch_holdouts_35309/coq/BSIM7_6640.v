(* BSIM7_6640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118087809 ops=164280928 p=8 *)
Lemma bsim_6640_00 : halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_0RF0LE_1RF0LD_1RG---_0RA1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 164280944). vm_cast_no_check (eq_refl (Some true)). Qed.
