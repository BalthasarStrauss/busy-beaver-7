(* BSIM7_1686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1284044345811 ops=4025344 p=12 *)
Lemma bsim_1686_00 : halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1RE0LD_0RF0RE_0LB1RA_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
