(* BSIM7_4833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84698847846419 ops=30124856 p=12 *)
Lemma bsim_4833_00 : halts (TM_from_str "1RB---_1LC1LB_0RD0LD_1RA1RE_1RG0RF_0RG1RF_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30124872). vm_cast_no_check (eq_refl (Some true)). Qed.
