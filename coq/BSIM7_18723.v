(* BSIM7_18723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648571466271 ops=24460637 p=12 *)
Lemma bsim_18723_00 : halts (TM_from_str "1RB1RF_1LC1LF_0LG0LD_0RE---_1RF0RA_1LC0RF_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24460653). vm_cast_no_check (eq_refl (Some true)). Qed.
