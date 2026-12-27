(* BSIM7_6634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91876278276525 ops=37756009 p=12 *)
Lemma bsim_6634_00 : halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LC1LD_---1RF_0RA1RA_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37756025). vm_cast_no_check (eq_refl (Some true)). Qed.
